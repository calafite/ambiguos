{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-07
-- modified: 2026-12-27

module Core.Check (
    CoreError (..),
    infer,
    check,
    inferSort,
    convertible,
    convertibleIn,
    weakHeadNormalize,
    whnfIn,
    shift,
    substituteTop,
) where

import AST (AccessConstant (..), AxiomConstant (..), Identifier (..), Literal (..), PrimOp (..), PrimType (..), QuotientConstant (..), Visibility (..))
import Control.Monad (unless, when, zipWithM)
import Control.Monad.State.Strict (StateT (..), evalStateT, get, put)
import Core.BuiltinData (builtinDeclaration)
import Core.Check.Case (CaseOps (..), inferCase, reduceCase, termToStringLiteral, textAsConstructor)
import Core.Check.Primitive (ArgumentForm (..), PrimitiveValue (..), argumentForms, primitiveOperation)
import Core.Error (CoreError (..))
import Core.Level
    ( Level (..)
    , levelEquivalentChecked
    , levelIsZero
    , levelNeverZero
    , levelNumeral
    , levelParameters
    )
import Core.Syntax (CaseAlt (..), DataDecl (coreDataConstructors, coreDataParameterCount, coreDataType), GlobalEnv (..), GlobalRef (..), Term (..), alternativeBody, globalTypeOf, typeSort)
import Core.Term (applicationSpine, applyMany, isClosedCore, shift, substituteTop)
import Data.Char (GeneralCategory (Surrogate), generalCategory, ord)
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe)
import Data.Set (Set)
import qualified Data.Set as Set
import qualified Data.Text as Text

type Normalize = StateT Int (Either CoreError)

{- | run a reduction or conversion with the budget the environment grants.
a run that an environment with a smaller budget started has less to spend.
-}
runNormalize :: GlobalEnv -> Normalize a -> Either CoreError a
runNormalize env action = evalStateT action (globalReductionBudget env)

{- | the environment a run nested inside the current one must use: half of what the current run has left.
every way back from a reduction into type inference goes through it, so a
chain of nested runs shrinks geometrically and ends in the budget error.
-}
nestedEnvironment :: GlobalEnv -> Normalize GlobalEnv
nestedEnvironment env = do
    fuel <- get
    pure env{globalReductionBudget = fuel `div` 2}

tick :: Normalize ()
tick = do
    fuel <- get
    when (fuel <= 0) (StateT (const (Left ConversionFuelExhausted)))
    put (fuel - 1)

{- | weak head normal form with definitions unfolded. the scope gives the types
of the free variables, so the extra rules for identity proofs can read the
type of a stuck proof; an unknown scope only lets closed proofs be read.
-}
whnf :: GlobalEnv -> Scope -> Set Identifier -> Term -> Normalize Term
whnf env scope unfolding term =
    tick >> case term of
        Application v f a -> do
            f' <- whnf env scope unfolding f
            case f' of
                Lambda _ _ body -> whnf env scope unfolding (substituteTop (computeLiterals env a) body)
                _ -> do
                    let stuck = Application v f' a
                    contracted <- contractStuck env scope stuck
                    maybe (pure stuck) (whnf env scope unfolding) contracted
        Let _ value body -> whnf env scope unfolding (substituteTop value body)
        Global (DefinitionRef name)
            | not (Set.member name unfolding)
            , Just definition <- Map.lookup name (globalDefinitions env) ->
                whnf env scope (Set.insert name unfolding) definition
        Case scrutinee motive alternatives -> do
            (scrutinee', contracted) <- contractCase env scope unfolding scrutinee alternatives
            case contracted of
                Just reduced -> whnf env scope unfolding reduced
                Nothing -> pure (Case scrutinee' motive alternatives)
        _ -> pure term

{- | weak head normal form without unfolding definitions at the head. the flag
tells whether a reduction happened, which resets the unfolding history.
-}
whnfNoDelta :: GlobalEnv -> Scope -> Term -> Normalize (Term, Bool)
whnfNoDelta env scope term =
    tick >> case term of
        Application v f a -> do
            (f', r1) <- whnfNoDelta env scope f
            case f' of
                Lambda _ _ body -> do
                    (res, _) <- whnfNoDelta env scope (substituteTop (computeLiterals env a) body)
                    pure (res, True)
                _ -> do
                    let stuck = Application v f' a
                    contracted <- contractStuck env scope stuck
                    case contracted of
                        Just reduced -> do
                            (res, _) <- whnfNoDelta env scope reduced
                            pure (res, True)
                        Nothing -> pure (stuck, r1)
        Let _ value body -> do
            (res, _) <- whnfNoDelta env scope (substituteTop value body)
            pure (res, True)
        Case scrutinee motive alternatives -> do
            (scrutinee', contracted) <- contractCase env scope Set.empty scrutinee alternatives
            case contracted of
                Just reduced -> do
                    (res, _) <- whnfNoDelta env scope reduced
                    pure (res, True)
                Nothing -> pure (Case scrutinee' motive alternatives, False)
        _ -> pure (term, False)

-- | contract a stuck application by the rule for the path eliminator, then by the rule for an integer operation.
contractStuck :: GlobalEnv -> Scope -> Term -> Normalize (Maybe Term)
contractStuck env scope term = do
    onPath <- contractPath env scope term
    case onPath of
        Just _ -> pure onPath
        Nothing -> do
            onQuotient <- contractQuotient env scope term
            case onQuotient of
                Just _ -> pure onQuotient
                Nothing -> contractPrimitive env scope term

{- | contract an operation applied to all the arguments it takes, as the
elaborator's evaluator does. the arguments are reduced first and the operation
fires only when every one is known, so an operation on an unknown term, a
division by zero has its specified result, while a negative power stays as it is.
the truth values are the
constructors of the boolean type the environment declares; with no such type
there is nothing to produce and the operation stays as it is. a
fold over the numbers below a literal is its start when there are none, and the
step at the last number and the fold over the others otherwise.
-}
contractPrimitive :: GlobalEnv -> Scope -> Term -> Normalize (Maybe Term)
contractPrimitive env scope term = case applicationSpine term of
    (PrimitiveOp operation, arguments)
        | Just forms <- argumentForms operation
        , length arguments == length forms
        , all ((== Explicit) . fst) arguments -> do
            known <- zipWithM (primitiveArgument env scope) forms (map snd arguments)
            pure (sequence known >>= primitiveOperation operation >>= primitiveTerm env)
    (PrimitiveOp IntFold, [resultType, (Explicit, rounds), (Explicit, start), (Explicit, step)]) -> do
        reduced <- whnf env scope Set.empty rounds
        let shorter count = applyMany (PrimitiveOp IntFold) [resultType, (Explicit, Literal (LitInt (count - 1))), (Explicit, start), (Explicit, step)]
            roundOf count
                | count <= 0 = start
                | otherwise = applyMany step [(Explicit, Literal (LitInt (count - 1))), (Explicit, shorter count)]
        pure (roundOf <$> integerLiteral reduced)
    _ -> pure Nothing

{- | the value of an integer operation whose arguments are written as literals, and any other term as it is.
an argument is passed on in this form, because a parameter that is read more than once would otherwise be computed
again at every use, and a loop that counts down would compute every earlier round again.
-}
computeLiterals :: GlobalEnv -> Term -> Term
computeLiterals env term = case applicationSpine term of
    (PrimitiveOp operation, arguments)
        | Just forms <- argumentForms operation
        , all (== IntegerForm) forms
        , length arguments == length forms
        , all ((== Explicit) . fst) arguments
        , Just known <- mapM (fmap IntegerValue . integerLiteral . snd) arguments ->
            fromMaybe term (primitiveOperation operation known >>= primitiveTerm env)
    _ -> term

{- | the value of an argument in the form that its operation reads, or nothing when it is not known.
a natural number and a text are known when their constructors are, down to the last one.
-}
primitiveArgument :: GlobalEnv -> Scope -> ArgumentForm -> Term -> Normalize (Maybe PrimitiveValue)
primitiveArgument env scope form term = do
    reduced <- whnf env scope Set.empty term
    case (form, applicationSpine reduced) of
        (IntegerForm, _) -> pure (IntegerValue <$> integerLiteral reduced)
        (FloatForm, (Literal (LitFloat number), [])) -> pure (Just (FloatValue number))
        (CharacterForm, (Literal (LitChar character), [])) -> pure (Just (CharacterValue character))
        (BooleanForm, (Global (ConstructorRef (Identifier "Bool") (Identifier name)), [])) -> pure (Just (BooleanValue (name == "True")))
        (NaturalForm, (Global (ConstructorRef (Identifier "Nat") (Identifier "Zero")), [])) -> pure (Just (IntegerValue 0))
        (NaturalForm, (Global (ConstructorRef (Identifier "Nat") (Identifier "Succ")), [(Explicit, number)])) -> do
            before <- primitiveArgument env scope NaturalForm number
            pure (case before of Just (IntegerValue count) -> Just (IntegerValue (count + 1)); _ -> Nothing)
        (TextForm, (Literal (LitString text), [])) -> pure (Just (TextValue text))
        (TextForm, (Global (ConstructorRef (Identifier "List") (Identifier "[]")), [_])) -> pure (Just (TextValue Text.empty))
        (TextForm, (Global (ConstructorRef (Identifier "List") (Identifier ":")), [_, (Explicit, first), (Explicit, others)])) -> do
            character <- primitiveArgument env scope CharacterForm first
            rest <- maybe (pure Nothing) (const (primitiveArgument env scope TextForm others)) character
            pure (case (character, rest) of (Just (CharacterValue known), Just (TextValue text)) -> Just (TextValue (Text.cons known text)); _ -> Nothing)
        _ -> pure Nothing

-- | the integer a term is, when it is an integer literal.
integerLiteral :: Term -> Maybe Integer
integerLiteral term = case term of
    Literal (LitInt value) -> Just value
    _ -> Nothing

-- | the term for a computed value: a literal, or a constructor of the type of truth values or of optional ones.
primitiveTerm :: GlobalEnv -> PrimitiveValue -> Maybe Term
primitiveTerm env value = case value of
    IntegerValue number -> Just (Literal (LitInt number))
    FloatValue number -> Just (Literal (LitFloat number))
    BooleanValue truth -> booleanConstructor env truth
    CharacterValue character -> Just (Literal (LitChar character))
    TextValue text -> Just (Literal (LitString text))
    OptionalCharacterValue found -> Just (applyMany (Global (ConstructorRef (Identifier "Maybe") (Identifier (maybe "Nothing" (const "Just") found)))) ((Implicit, PrimitiveType PTChar) : [(Explicit, Literal (LitChar character)) | Just character <- [found]]))

{- | the constructor for a truth value, from the datatype named Bool when the
environment has one with both constructors, and from no other datatype.
-}
booleanConstructor :: GlobalEnv -> Bool -> Maybe Term
booleanConstructor env truth = do
    let owner = Identifier "Bool"
    declaration <- Map.lookup owner (globalDataDeclarations env)
    let constructors = coreDataConstructors declaration
        name = Identifier (if truth then "True" else "False")
    _ <- Map.lookup (Identifier (if truth then "False" else "True")) constructors
    _ <- Map.lookup name constructors
    pure (Global (ConstructorRef owner name))

{- | contract a path eliminator at reflexivity. for any other proof, compare its
ends only when the motive's result sort is known to be positive. a proposition-
valued motive stays stuck, and the proof is never reduced to decide whether it
is reflexivity.
-}
contractPath :: GlobalEnv -> Scope -> Term -> Normalize (Maybe Term)
contractPath env scope term = case applicationSpine term of
    (J, [(Explicit, _), (Explicit, left), (_, motive), (Explicit, base), (Explicit, right), (Explicit, proof)]) -> do
        canonical <-
            if isReflexivityProof proof
                then pure True
                else do
                    nested <- nestedEnvironment env
                    let locals = fromMaybe [] scope
                    motiveType <- inferOrUnknown nested locals motive
                    case motiveType of
                        Nothing -> pure False
                        Just inferred -> do
                            resultSort <- liftCore (motiveResultSort nested locals inferred)
                            case resultSort of
                                Just (Sort level) | levelNeverZero level -> conv env scope Set.empty Set.empty left right
                                _ -> pure False
        pure (if canonical then Just base else Nothing)
    _ -> pure Nothing

{- | contract a lift applied to all six of its arguments when its class is built.

the function is applied to the element the class was made of, which is the only
computation rule of a quotient. a class that is a variable, a stuck term or a
cast along an assumed identity is not built, so the lift stays as it is, and the
respect proof is never looked at.
-}
contractQuotient :: GlobalEnv -> Scope -> Term -> Normalize (Maybe Term)
contractQuotient env scope term = case applicationSpine term of
    (Quotient QuotientLift, [(Explicit, _), (Explicit, _), (Explicit, _), (Explicit, function), (Explicit, _), (Explicit, quotient)]) -> do
        built <- whnf env scope Set.empty quotient
        pure $ case applicationSpine built of
            (Quotient QuotientMake, [(Explicit, _), (Explicit, _), (Explicit, element)]) -> Just (Application Explicit function element)
            _ -> Nothing
    _ -> pure Nothing

-- | tell whether a term is reflexivity applied to its two arguments.
isReflexivityProof :: Term -> Bool
isReflexivityProof term = case applicationSpine term of
    (Reflexivity, [(Explicit, _), (Explicit, _)]) -> True
    _ -> False

{- | contract a case, returning its scrutinee as far as it was reduced and the body it computes to.

a match with one branch for reflexivity follows the rule for the path
eliminator: it reads the type of the proof and compares the two ends, and the
proof itself is not reduced. only when the core cannot read that type, because
the proof mentions a variable of an unknown scope, is the proof reduced to see
whether it is reflexivity. every other match reduces its scrutinee, also when
the scrutinee is a proof, as recursion on accessibility needs.
-}
contractCase :: GlobalEnv -> Scope -> Set Identifier -> Term -> [CaseAlt] -> Normalize (Term, Maybe Term)
contractCase env scope unfolding scrutinee alternatives = case alternatives of
    [ReflAlt body]
        | isReflexivityProof scrutinee -> pure (scrutinee, Just body)
        | otherwise -> do
            ends <- identityEnds env scope scrutinee
            case ends of
                Nothing -> reduced
                Just (left, right) -> do
                    agreeing <- conv env scope Set.empty Set.empty left right
                    pure (scrutinee, if agreeing then Just body else Nothing)
    _ -> reduced
  where
    reduced = do
        scrutinee' <- whnf env scope unfolding scrutinee
        pure (scrutinee', reduceCase env scrutinee' alternatives)

{- | the two ends of the identity that a term is a proof of. the type of the
proof is inferred by the core itself in a nested run; a proof whose type
cannot be read in the scope has no known ends.
-}
identityEnds :: GlobalEnv -> Scope -> Term -> Normalize (Maybe (Term, Term))
identityEnds env scope proof = do
    nested <- nestedEnvironment env
    proofType <- inferOrUnknown nested (fromMaybe [] scope) proof
    case proofType of
        Nothing -> pure Nothing
        Just inferred -> do
            normalized <- liftCore (whnfIn nested (fromMaybe [] scope) inferred)
            pure $ case applicationSpine normalized of
                (Identity, [(Explicit, _), (Explicit, left), (Explicit, right)]) -> Just (left, right)
                _ -> Nothing

unfoldHead :: GlobalEnv -> Set Identifier -> Term -> Maybe (Identifier, Term)
unfoldHead env unfolded term = case applicationSpine term of
    (Global (DefinitionRef name), args)
        | not (Set.member name unfolded)
        , Just def <- Map.lookup name (globalDefinitions env) ->
            Just (name, applyMany def args)
    _ -> Nothing

allM :: (Monad m) => (a -> m Bool) -> [a] -> m Bool
allM _ [] = pure True
allM predicate (x : xs) = do
    ok <- predicate x
    if ok then allM predicate xs else pure False

(&&^) :: (Monad m) => m Bool -> m Bool -> m Bool
left &&^ right = do
    ok <- left
    if ok then right else pure False

{- | the types of the local binders in scope, innermost first. nothing means
the scope is unknown, so no term in it may be shown to be a proof.
-}
type Scope = Maybe [Term]

-- | enter a binder of the given domain.
enterBinder :: Term -> Scope -> Scope
enterBinder domain = fmap (domain :)

{- | compare two terms up to definitional equality and proof irrelevance.

identical terms are accepted at once, and then the question is asked whether
they are proofs, before either one is reduced: two proofs of one proposition are
equal whatever they contain, and reducing a proof may never end. so a term known
to be a proof is decided by its proposition alone. every other pair is reduced
without definitions, and only when that leaves a difference are definitions
unfolded and the structures compared. reduction can remove a variable that kept
the core from reading a type, so an open question is asked once more after it.
-}
conv :: GlobalEnv -> Scope -> Set Identifier -> Set Identifier -> Term -> Term -> Normalize Bool
conv env scope unfoldedL unfoldedR left right = do
    tick
    if left == right
        then pure True
        else do
            before <- compareAsProofs env scope left right
            settledBy before $ do
                (l, reducedL) <- whnfNoDelta env scope left
                (r, reducedR) <- whnfNoDelta env scope right
                if l == r
                    then pure True
                    else do
                        after <- if before == NotReadable then compareAsProofs env scope l r else pure before
                        settledBy after (convStructure env scope (unfoldedAfter reducedL unfoldedL) (unfoldedAfter reducedR unfoldedR) l r)
  where
    unfoldedAfter reduced unfolded = if reduced then Set.empty else unfolded
    settledBy comparison undecided = case comparison of
        ProofsOfOne -> pure True
        ProofsOfTwo -> pure False
        NotProofs -> undecided
        NotReadable -> undecided

{- | the structural part of conversion on terms already reduced without
definitions and already found different: literal text, congruence under one
head definition, delta unfolding and a congruence step. it never tries proof
irrelevance at its own top, since the caller has just done so; every
recursive comparison of a subterm goes back through the full wrapper.
-}
convStructure :: GlobalEnv -> Scope -> Set Identifier -> Set Identifier -> Term -> Term -> Normalize Bool
convStructure env scope unfoldedL unfoldedR l r =
    case (termToStringLiteral env l, termToStringLiteral env r) of
        (Just leftText, Just rightText) -> pure (leftText == rightText)
        _ -> case (applicationSpine l, applicationSpine r) of
            ((Global (DefinitionRef nL), lArgs), (Global (DefinitionRef nR), rArgs))
                | nL == nR
                , length lArgs == length rArgs
                , map fst lArgs == map fst rArgs -> do
                    sameArgs <- allM (\((_, a), (_, b)) -> conv env scope Set.empty Set.empty a b) (zip lArgs rArgs)
                    if sameArgs then pure True else unfoldStep
            _ -> unfoldStep
  where
    unfoldStep = case (unfoldHead env unfoldedL l, unfoldHead env unfoldedR r) of
        (Just (nameL, l'), Nothing) -> unfolded (Set.insert nameL unfoldedL) unfoldedR l' r
        (Nothing, Just (nameR, r')) -> unfolded unfoldedL (Set.insert nameR unfoldedR) l r'
        (Just (nameL, l'), Just (nameR, r')) -> unfolded (Set.insert nameL unfoldedL) (Set.insert nameR unfoldedR) l' r'
        (Nothing, Nothing) -> structural

    unfolded nextL nextR l' r' = do
        tick
        (l'', reducedL) <- whnfNoDelta env scope l'
        (r'', reducedR) <- whnfNoDelta env scope r'
        if l'' == r''
            then pure True
            else convStructure env scope (if reducedL then Set.empty else nextL) (if reducedR then Set.empty else nextR) l'' r''

    structural = case (l, r) of
        (Sort leftLevel, Sort rightLevel) -> liftCore (either (const (Left LevelComparisonExhausted)) Right (levelEquivalentChecked leftLevel rightLevel))
        (Lambda v1 d1 b1, Lambda v2 d2 b2) ->
            pure (v1 == v2) &&^ conv env scope Set.empty Set.empty d1 d2 &&^ conv env (enterBinder d1 scope) Set.empty Set.empty b1 b2
        (Lambda v d b, other) -> convEta v d b other False
        (other, Lambda v d b) -> convEta v d b other True
        (Pi v1 d1 b1, Pi v2 d2 b2) ->
            pure (v1 == v2) &&^ conv env scope Set.empty Set.empty d1 d2 &&^ conv env (enterBinder d1 scope) Set.empty Set.empty b1 b2
        (Application v1 f1 a1, Application v2 f2 a2) ->
            pure (v1 == v2) &&^ conv env scope Set.empty Set.empty f1 f2 &&^ conv env scope Set.empty Set.empty a1 a2
        (Literal (LitString text), other)
            | isListCell other -> conv env scope Set.empty Set.empty (textAsConstructor text) other
        (other, Literal (LitString text))
            | isListCell other -> conv env scope Set.empty Set.empty other (textAsConstructor text)
        (ByRun a, ByRun b) ->
            conv env scope Set.empty Set.empty a b
        (Case s1 m1 alts1, Case s2 m2 alts2) ->
            pure (length alts1 == length alts2)
                &&^ conv env scope Set.empty Set.empty s1 s2
                &&^ conv env scope Set.empty Set.empty m1 m2
                &&^ allM (uncurry (sameAlt s1)) (zip alts1 alts2)
        _ -> pure (l == r)

    -- \| tells whether a term is built by a constructor of lists.
    isListCell term = case applicationSpine term of
        (Global (ConstructorRef (Identifier "List") _), _) -> True
        _ -> False

    -- \| compares a function written as a lambda with any other term by applying the other term to the bound variable, which is the eta rule; the flag says which side the lambda came from.
    convEta visibility domain body other flipped =
        let applied = Application visibility (shift 1 0 other) (Bound 0)
            inner = enterBinder domain scope
         in if flipped
                then conv env inner Set.empty Set.empty applied body
                else conv env inner Set.empty Set.empty body applied

    sameAlt scrutinee alt1 alt2 = case (alt1, alt2) of
        (ConstructorAlt r1 c1 b1, ConstructorAlt r2 c2 b2)
            | r1 == r2 && c1 == c2 -> do
                inner <- alternativeScope env scope scrutinee r1 c1
                conv env inner unfoldedL unfoldedR b1 b2
        (LiteralAlt l1 b1, LiteralAlt l2 b2)
            | l1 == l2 -> conv env scope unfoldedL unfoldedR b1 b2
        (DefaultAlt b1, DefaultAlt b2) -> conv env scope unfoldedL unfoldedR b1 b2
        (ReflAlt b1, ReflAlt b2) -> conv env scope unfoldedL unfoldedR b1 b2
        _ -> pure False

-- | what the types of two terms say about them as proofs.
data ProofComparison
    = -- | both are proofs of one proposition, so they are equal.
      ProofsOfOne
    | -- | both are proofs, of propositions that differ, so they are not.
      ProofsOfTwo
    | -- | the first is data, a type or a proposition, and so is the second in a well typed comparison.
      NotProofs
    | -- | the type of one of them cannot be read in the scope.
      NotReadable
    deriving (Eq)

{- | decide whether two terms are proofs of one proposition, without reducing either.
the core derives everything itself: it infers the type of the left term in
the given scope, requires that type to live in the proposition sort by
inferring that sort, and requires the right term's inferred type to be
convertible with it. a type former and a literal are never proofs, so nothing
is inferred for them. an unknown scope has no known local, so
only terms that mention no local variable can be inferred in it, and any
other term has no type there. only an exhausted conversion budget is
reported as a failure.
-}
compareAsProofs :: GlobalEnv -> Scope -> Term -> Term -> Normalize ProofComparison
compareAsProofs env scope left right
    | neverProof left || neverProof right = pure NotProofs
    | otherwise = do
        tick
        nested <- nestedEnvironment env
        leftType <- inferOrUnknown nested locals left
        case leftType of
            Nothing -> pure NotReadable
            Just proposition -> do
                isProposition <- liftCore (sortIsProposition nested locals proposition)
                if not isProposition
                    then pure NotProofs
                    else do
                        rightType <- inferOrUnknown nested locals right
                        case rightType of
                            Nothing -> pure NotReadable
                            Just other -> do
                                same <- conv env (Just locals) Set.empty Set.empty proposition other
                                pure (if same then ProofsOfOne else ProofsOfTwo)
  where
    locals = fromMaybe [] scope
    neverProof term = case term of
        Prop -> True
        Sort _ -> True
        Pi{} -> True
        Literal _ -> True
        PrimitiveType _ -> True
        _ -> False

{- | the scope of a constructor alternative: the types of its fields, innermost first, over the scope of the match.

the core reads them from the declaration, with the parameters that the type of
the scrutinee gives. when the scope of the match is unknown, or anything does
not fit, the scope of the alternative is unknown, which only makes the
comparison weaker.
-}
alternativeScope :: GlobalEnv -> Scope -> Term -> GlobalRef -> Int -> Normalize Scope
alternativeScope env scope scrutinee constructor count = case scope of
    Nothing -> pure Nothing
    Just locals -> do
        nested <- nestedEnvironment env
        scrutineeType <- inferOrUnknown nested locals scrutinee
        arguments <- maybe (pure Nothing) (fmap (familyArguments . applicationSpine) . liftCore . whnfIn nested locals) scrutineeType
        case (,) <$> arguments <*> globalTypeOf env constructor of
            Nothing -> pure Nothing
            Just (parameters, constructorType) -> do
                fields <- afterParameters nested locals parameters constructorType
                maybe (pure Nothing) (bindFields nested count locals) fields
  where
    familyArguments (headTerm, arguments) = case (headTerm, constructor) of
        (Global (DataRef name), ConstructorRef owner _)
            | name == owner
            , Just declaration <- Map.lookup owner (globalDataDeclarations env) ->
                Just (map snd (take (coreDataParameterCount declaration) arguments))
        _ -> Nothing
    afterParameters nested locals parameters constructorType = case parameters of
        [] -> pure (Just constructorType)
        parameter : rest -> do
            normalized <- liftCore (whnfIn nested locals constructorType)
            case normalized of
                Pi _ _ codomain -> afterParameters nested locals rest (substituteTop parameter codomain)
                _ -> pure Nothing
    bindFields nested remaining locals fieldTypes
        | remaining == 0 = pure (Just locals)
        | otherwise = do
            normalized <- liftCore (whnfIn nested locals fieldTypes)
            case normalized of
                Pi _ domain codomain -> bindFields nested (remaining - 1) (domain : locals) codomain
                _ -> pure Nothing

{- | infer a type, answering nothing when the term has none in this scope.
an exhausted budget still fails, because it says nothing about the term.
-}
inferOrUnknown :: GlobalEnv -> [Term] -> Term -> Normalize (Maybe Term)
inferOrUnknown env locals term = case infer env locals term of
    Right inferred -> pure (Just inferred)
    Left ConversionFuelExhausted -> liftCore (Left ConversionFuelExhausted)
    Left LevelComparisonExhausted -> liftCore (Left LevelComparisonExhausted)
    Left _ -> pure Nothing

{- | tell whether the inferred sort of a type is the proposition sort.
a type without a sort answers no, and an exhausted budget fails.
-}
sortIsProposition :: GlobalEnv -> [Term] -> Term -> Either CoreError Bool
sortIsProposition env locals ty = case inferSort env locals ty of
    Right (Sort level) -> Right (levelIsZero level)
    Right _ -> Right False
    Left LevelComparisonExhausted -> Left LevelComparisonExhausted
    Left ConversionFuelExhausted -> Left ConversionFuelExhausted
    Left _ -> Right False

-- | lift a core result into the conversion monad, keeping its failure.
liftCore :: Either CoreError a -> Normalize a
liftCore = either (StateT . const . Left) pure

{- | decide conversion of two closed terms. a free variable has no known type
here, so proof irrelevance never applies to a term that mentions one.
-}
convertible :: GlobalEnv -> Term -> Term -> Either CoreError Bool
convertible env = convertibleIn env []

{- | decide conversion of two terms whose free variables have the given types,
innermost first. proofs of one proposition are interchangeable.
-}
convertibleIn :: GlobalEnv -> [Term] -> Term -> Term -> Either CoreError Bool
convertibleIn env locals left right = runNormalize env (conv env (Just locals) Set.empty Set.empty left right)

-- | weak head normal form of a closed term, or of one whose free variables are unknown.
whnfPure :: GlobalEnv -> Term -> Either CoreError Term
whnfPure env term = runNormalize env (whnf env Nothing Set.empty term)

-- | weak head normal form of a term whose free variables have the given types, innermost first.
whnfIn :: GlobalEnv -> [Term] -> Term -> Either CoreError Term
whnfIn env locals term = runNormalize env (whnf env (Just locals) Set.empty term)

-- | weak-head normal form under the global definitions.
weakHeadNormalize :: GlobalEnv -> Term -> Either CoreError Term
weakHeadNormalize = whnfPure

{- | infer a term's type in the local context. binders are checked by sort,
products use impredicative proposition formation, and failures remain explicit.
-}
infer :: GlobalEnv -> [Term] -> Term -> Either CoreError Term
infer env locals term = case term of
    Bound i
        | i >= 0, i < length locals -> Right (shift (i + 1) 0 (locals !! i))
        | otherwise -> Left (UnboundBound i)
    Global name -> maybe (Left (UnboundGlobal name)) Right (globalTypeOf env name)
    Sort level -> Right (Sort (successorLevel level))
    Pi _ domain codomain -> do
        domainSort <- inferSort env locals domain
        codomainSort <- inferSort env (domain : locals) codomain
        productSort domainSort codomainSort
    Lambda visibility domain body -> do
        _ <- inferSort env locals domain
        bodyType <- infer env (domain : locals) body
        pure (Pi visibility domain bodyType)
    Application visibility function argument
        | isPathConstant function -> inferPathFamily env locals function visibility argument
        | otherwise -> do
            functionType <- infer env locals function >>= whnfIn env locals
            case functionType of
                Pi expected domain codomain -> do
                    when (expected /= visibility) (Left (VisibilityMismatch expected visibility))
                    checkArgument function domain
                    pure (substituteTop argument codomain)
                _ -> Left (ExpectedPi functionType)
      where
        checkArgument applied domain = case applicationSpine applied of
            (J, [_, _]) -> checkMotive env locals argument domain
            (Quotient QuotientLift, [_, _]) -> checkLiftTarget env locals argument
            _ -> check env locals argument domain
    Let annotation value body -> case inferOpaqueLet env locals term of
        Right found -> Right found
        Left LevelComparisonExhausted -> Left LevelComparisonExhausted
        Left _ -> do
            _ <- inferSort env locals annotation
            check env locals value annotation
            infer env locals (substituteTop value body)
    Literal literal -> case literal of
        LitInt _ -> Right (PrimitiveType PTInt)
        LitFloat _ -> Right (PrimitiveType PTFloat)
        LitChar character
            | generalCategory character == Surrogate -> Left (InvalidCharacter (ord character))
            | otherwise -> Right (PrimitiveType PTChar)
        LitString _ -> do
            checkBuiltinData env (Identifier "List")
            Right charList
    PrimitiveType PTIO -> Right (Pi Explicit typeSort typeSort)
    PrimitiveType PTArray -> Right (Pi Explicit typeSort typeSort)
    PrimitiveType _ -> Right typeSort
    PrimitiveOp operation -> do
        let opType = primitiveOpType operation
        mapM_ (checkBuiltinData env) (Set.toList (Set.fromList (termDataRefs opType)))
        Right opType
    Identity -> Right (identityTypeOver typeSort)
    Reflexivity -> Right (reflexivityTypeOver typeSort)
    J -> Right (jTypeOver typeSort)
    Quotient constant -> Right (quotientSignature constant typeSort)
    Axiom constant -> Right (axiomSignature constant)
    Access constant -> do
        checkBuiltinData env (Identifier "Acc")
        Right (accessSignature constant)
    Void -> Right typeSort
    Abort -> Right (abortTypeOver typeSort)
    ByRun body -> do
        when (not (isClosedCore body)) (Left (ByRunNotClosed body))
        let boolName = Identifier "Bool"
            boolType = Global (DataRef boolName)
            trueRef = ConstructorRef boolName (Identifier "True")
        checkBuiltinData env boolName
        check env [] body boolType
        if body `elem` Map.elems (globalRunFacts env)
            then pure (identityApplied boolType body (Global trueRef))
            else Left (UnrecordedByRunFact body)
    Case scrutinee motive alternatives ->
        inferCase
            CaseOps{caseInfer = infer env, caseCheck = check env, caseWhnf = whnfIn env, caseConvertible = convertibleIn env}
            env
            locals
            scrutinee
            motive
            alternatives

{- | tell whether a term is one of the constants that take the type they range
over first: the identity type, reflexivity, the path eliminator and the
empty eliminator. the sort that type lives in decides the sort of their other
types, so none of them has one closed signature. an unapplied constant has
the signature at the lowest type sort.
-}
isPathConstant :: Term -> Bool
isPathConstant term = case term of
    Identity -> True
    Reflexivity -> True
    J -> True
    Abort -> True
    Quotient _ -> True
    _ -> False

{- | infer the application of one of these constants to its first argument.
the argument must be a type; its sort, a type universe or the proposition
sort, replaces the lowest type sort in the signature, so the identity type
over any type is a proposition, whatever universe the type lives in.
-}
inferPathFamily :: GlobalEnv -> [Term] -> Term -> Visibility -> Term -> Either CoreError Term
inferPathFamily env locals constant visibility argument = do
    domainSort <- inferSort env locals argument
    case pathSignature constant domainSort of
        Pi expected _ codomain -> do
            when (expected /= visibility) (Left (VisibilityMismatch expected visibility))
            pure (substituteTop argument codomain)
        other -> Left (ExpectedPi other)

-- | the signature of an identity family constant over a type of the given sort.
pathSignature :: Term -> Term -> Term
pathSignature constant domainSort = case constant of
    Identity -> identityTypeOver domainSort
    Reflexivity -> reflexivityTypeOver domainSort
    Abort -> abortTypeOver domainSort
    Quotient quotientConstant -> quotientSignature quotientConstant domainSort
    _ -> jTypeOver domainSort

{- | accept the target of a lift, which may be a type of any universe or a proposition.

the signature of a lift writes its target in the lowest type sort, but the
target is only required to be a type, so it is checked for having a sort of its
own and nothing else. the rest of the signature mentions it by name.
-}
checkLiftTarget :: GlobalEnv -> [Term] -> Term -> Either CoreError ()
checkLiftTarget env locals target = () <$ inferSort env locals target

{- | check the motive of the path eliminator against its expected type. the
expected type ends in the lowest type sort, but the eliminator may return a
proof or a value of any universe, so the motive is checked against the
expected type with the sort its own type ends in. a motive whose type does
not end in a sort is checked against the expected type as written.
-}
checkMotive :: GlobalEnv -> [Term] -> Term -> Term -> Either CoreError ()
checkMotive env locals motive expected = do
    motiveType <- infer env locals motive
    result <- motiveResultSort env locals motiveType
    case result of
        Just resultSort | Just adapted <- withResultSort resultSort expected -> check env locals motive adapted
        _ -> check env locals motive expected

-- | the sort a motive type ends in after its binders, when it ends in one.
motiveResultSort :: GlobalEnv -> [Term] -> Term -> Either CoreError (Maybe Term)
motiveResultSort env locals motiveType = case whnfIn env locals motiveType of
    Right (Sort level) -> Right (Just (Sort level))
    Right (Pi _ domain codomain) -> motiveResultSort env (domain : locals) codomain
    Left ConversionFuelExhausted -> Left ConversionFuelExhausted
    Left LevelComparisonExhausted -> Left LevelComparisonExhausted
    _ -> Right Nothing

{- | replace the lowest type sort a motive type ends in by the given sort.
a type that does not end in the lowest type sort has no such variant.
-}
withResultSort :: Term -> Term -> Maybe Term
withResultSort resultSort motiveType = case motiveType of
    Pi visibility domain codomain -> Pi visibility domain <$> withResultSort resultSort codomain
    Sort (LevelSucc LevelZero) -> Just resultSort
    _ -> Nothing

{- | infer the type of a let, or of a let directly inside another, with every variable as an unknown of its type.
this fails when a body is only well typed because of the value of a variable. the caller then puts the
value in the place of the variable, which is the rule in full, since a let is equal to its body with the
value put in. it is not the first choice because it checks the value again wherever the body uses it.
-}
inferOpaqueLet :: GlobalEnv -> [Term] -> Term -> Either CoreError Term
inferOpaqueLet env locals term = case term of
    Let annotation value body -> do
        _ <- inferSort env locals annotation
        check env locals value annotation
        substituteTop value <$> inferOpaqueLet env (annotation : locals) body
    _ -> infer env locals term

{- | infer the sort of a well-typed expression without identifying proposition
and type universes. non-sort types fail with an expected-sort error.
-}
inferSort :: GlobalEnv -> [Term] -> Term -> Either CoreError Term
inferSort env locals term = do
    ty <- infer env locals term >>= whnfIn env locals
    case ty of
        Sort level -> Right (Sort level)
        _ -> Left (ExpectedSort ty)

-- | construct the successor, retaining a compact representation for closed ranks.
successorLevel :: Level -> Level
successorLevel level
    | Set.null (levelParameters level), Just numeral <- levelNumeral level =
        if numeral == 0 then LevelSucc LevelZero else LevelNumeral (fromInteger (numeral + 1))
    | otherwise = LevelSucc level

-- | retain closed levels compactly while leaving symbolic levels intact.
closedLevel :: Level -> Level
closedLevel level
    | Set.null (levelParameters level), Just numeral <- levelNumeral level = case numeral of
        0 -> LevelZero
        1 -> LevelSucc LevelZero
        _ -> LevelNumeral (fromInteger numeral)
    | otherwise = level

-- | form the impredicative product sort from two valid sorts.
productSort :: Term -> Term -> Either CoreError Term
productSort (Sort domainLevel) (Sort codomainLevel) = Right (Sort (closedLevel (LevelIMax domainLevel codomainLevel)))
productSort domainSort codomainSort = case domainSort of
    Sort _ -> Left (ExpectedSort codomainSort)
    _ -> Left (ExpectedSort domainSort)

{- | check a term against a type. the type of the term must be convertible to
the expected one: sorts are not cumulative, so a type of one universe is not
a type of another, and the sort of propositions is only itself.
-}
check :: GlobalEnv -> [Term] -> Term -> Term -> Either CoreError ()
check env locals term expected = do
    actual <- infer env locals term
    accepted <- convertibleIn env locals actual expected
    when (not accepted) (Left (TypeMismatch expected actual))

{- | refuse a type of a literal or an operation when a datatype that it names is
not declared exactly as the core reads it. the constructors are compared too,
since a literal is a member that none of them builds.
-}
checkBuiltinData :: GlobalEnv -> Identifier -> Either CoreError ()
checkBuiltinData env name = case (Map.lookup name (globalDataDeclarations env), builtinDeclaration name) of
    (Nothing, _) -> Left (UnboundGlobal (DataRef name))
    (Just declared, Just (expectedOrder, expected))
        | Map.lookup name (globalDataConstructorOrder env) == Just expectedOrder -> do
            same <- builtinShape declared expected
            unless same (Left (NonstandardData name))
    _ -> Left (NonstandardData name)

-- | compare the trusted datatype shape, using semantic equality only for levels.
builtinShape :: DataDecl -> DataDecl -> Either CoreError Bool
builtinShape declared expected
    | coreDataParameterCount declared /= coreDataParameterCount expected = Right False
    | Map.keysSet actualConstructors /= Map.keysSet expectedConstructors = Right False
    | otherwise = do
        sameType <- builtinTerm (coreDataType declared) (coreDataType expected)
        if sameType
            then and <$> sequence [builtinTerm actual wanted | (actual, wanted) <- zip (Map.elems actualConstructors) (Map.elems expectedConstructors)]
            else Right False
  where
    actualConstructors = coreDataConstructors declared
    expectedConstructors = coreDataConstructors expected

-- | compare the structure of a trusted signature without unfolding definitions.
builtinTerm :: Term -> Term -> Either CoreError Bool
builtinTerm left right
    | left == right = Right True
    | otherwise = case (left, right) of
        (Sort first, Sort second) -> either (const (Left LevelComparisonExhausted)) Right (levelEquivalentChecked first second)
        (Pi first domain body, Pi second expectedDomain expectedBody)
            | first == second -> both (builtinTerm domain expectedDomain) (builtinTerm body expectedBody)
        (Application first function argument, Application second expectedFunction expectedArgument)
            | first == second -> both (builtinTerm function expectedFunction) (builtinTerm argument expectedArgument)
        _ -> Right False
  where
    -- | stop on a mismatch while preserving comparison failures.
    both first second = do
        matched <- first
        if matched then second else Right False

-- | the datatypes that a term mentions.
termDataRefs :: Term -> [Identifier]
termDataRefs term = case term of
    Global (DataRef name) -> [name]
    Lambda _ d b -> termDataRefs d ++ termDataRefs b
    Application _ f a -> termDataRefs f ++ termDataRefs a
    Pi _ d c -> termDataRefs d ++ termDataRefs c
    Let t v b -> termDataRefs t ++ termDataRefs v ++ termDataRefs b
    Case s m alts -> termDataRefs s ++ termDataRefs m ++ concatMap (termDataRefs . alternativeBody) alts
    ByRun b -> termDataRefs b
    _ -> []

charList :: Term
charList = Application Explicit (Global (DataRef (Identifier "List"))) (PrimitiveType PTChar)

identityApplied :: Term -> Term -> Term -> Term
identityApplied ty left right =
    Application Explicit (Application Explicit (Application Explicit Identity ty) left) right

-- | the identity type over a type of the given sort. it is a proposition.
identityTypeOver :: Term -> Term
identityTypeOver domainSort = Pi Explicit domainSort (Pi Explicit (Bound 0) (Pi Explicit (Bound 1) Prop))

-- | reflexivity over a type of the given sort.
reflexivityTypeOver :: Term -> Term
reflexivityTypeOver domainSort =
    Pi Explicit domainSort
        $ Pi Explicit (Bound 0)
        $ identityApplied (Bound 1) (Bound 0) (Bound 0)

{- | the path eliminator over a type of the given sort. the motive ends in the
lowest type sort here, and the application rule widens it to the sort of the motive it is given.
-}
jTypeOver :: Term -> Term
jTypeOver domainSort =
    Pi Explicit domainSort
        $ Pi Explicit (Bound 0) -- a
        $ Pi Explicit motive -- x
        $ Pi Explicit base -- p
        $ Pi Explicit (Bound 3) -- d
        $ Pi Explicit (identityApplied (Bound 4) (Bound 3) (Bound 0)) -- y
        $ Application Explicit (Application Explicit (Bound 3) (Bound 1)) (Bound 0) -- p
  where
    motive = Pi Explicit (Bound 1) (Pi Explicit (identityApplied (Bound 2) (Bound 1) (Bound 0)) typeSort)
    base =
        Application
            Explicit
            (Application Explicit (Bound 0) (Bound 1))
            (Application Explicit (Application Explicit Reflexivity (Bound 2)) (Bound 1))

{- | the signature of a kernel axiom, stated by the core itself.

propext takes two implicit propositions and a proof of each implication, and
returns a proof that the two propositions are identical. the core states it here
so that no lowered context can name an axiom of its own.
-}
axiomSignature :: AxiomConstant -> Term
axiomSignature constant = case constant of
    AxiomPropext ->
        Pi Implicit Prop
            $ Pi Implicit Prop
            $ Pi Explicit (Pi Explicit (Bound 1) (Bound 1))
            $ Pi Explicit (Pi Explicit (Bound 1) (Bound 3))
            $ identityApplied Prop (Bound 3) (Bound 2)

{- | the signature of an accessibility constant, stated by the core itself.

the carrier type and the result family live in the lowest type universe, and
the relation returns propositions. the equation asserts the one-step unfolding
of accessibility recursion with explicit domains on both step lambdas.
-}
accessSignature :: AccessConstant -> Term
accessSignature constant = case constant of
    AccessFix ->
        Pi Explicit typeSort
            $ Pi Explicit (Pi Explicit (Bound 0) (Pi Explicit (Bound 1) Prop))
            $ Pi Explicit (Pi Explicit (Bound 1) typeSort)
            $ Pi Explicit stepType
            $ Pi Explicit (Bound 3)
            $ Pi Explicit (accApplied (Bound 4) (Bound 3) (Bound 0))
            $ Application Explicit (Bound 3) (Bound 1)
    AccessFixEq ->
        Pi Explicit typeSort
            $ Pi Explicit (Pi Explicit (Bound 0) (Pi Explicit (Bound 1) Prop))
            $ Pi Explicit (Pi Explicit (Bound 1) typeSort)
            $ Pi Explicit stepType
            $ Pi Explicit (Bound 3)
            $ Pi Explicit (accApplied (Bound 4) (Bound 3) (Bound 0))
            $ Pi Explicit kType
            $ identityApplied (Application Explicit (Bound 4) (Bound 2)) lhs rhs
  where
    accApplied carrier relation element =
        applyMany (Global (DataRef (Identifier "Acc"))) [(Explicit, carrier), (Explicit, relation), (Explicit, element)]
    stepType =
        Pi Explicit (Bound 2)
            $ Pi Explicit
                ( Pi Explicit (Bound 3)
                    $ Pi Explicit (Application Explicit (Application Explicit (Bound 3) (Bound 0)) (Bound 1))
                    $ Application Explicit (Bound 3) (Bound 1)
                )
            $ Application Explicit (Bound 2) (Bound 1)
    kType =
        Pi Explicit (Bound 5)
            $ Pi Explicit (Application Explicit (Application Explicit (Bound 5) (Bound 0)) (Bound 2))
            $ accApplied (Bound 7) (Bound 6) (Bound 1)
    lhs =
        applyMany
            (Access AccessFix)
            [ (Explicit, Bound 6)
            , (Explicit, Bound 5)
            , (Explicit, Bound 4)
            , (Explicit, Bound 3)
            , (Explicit, Bound 2)
            , (Explicit, Bound 1)
            ]
    rhs =
        Application
            Explicit
            (Application Explicit (Bound 3) (Bound 2))
            ( Lambda Explicit (Bound 6)
                $ Lambda Explicit (Application Explicit (Application Explicit (Bound 6) (Bound 0)) (Bound 3))
                $ applyMany
                    (Access AccessFix)
                    [ (Explicit, Bound 8)
                    , (Explicit, Bound 7)
                    , (Explicit, Bound 6)
                    , (Explicit, Bound 5)
                    , (Explicit, Bound 1)
                    , (Explicit, Application Explicit (Application Explicit (Bound 2) (Bound 1)) (Bound 0))
                    ]
            )

{- | the signature of a quotient constant over a carrier of the given sort.

the carrier is a type of a universe and the relation is a function into the
proposition sort, so a quotient lives in the universe of its carrier. a lift
names its target in the lowest type sort here and the application rule reads the
real sort of the target it is given. the induction principle fixes its motive to
propositions, and soundness is an identity between two classes.
-}
quotientSignature :: QuotientConstant -> Term -> Term
quotientSignature constant domainSort = case constant of
    QuotientType -> Pi Explicit domainSort (Pi Explicit (relationOver 0) domainSort)
    QuotientMake ->
        Pi Explicit domainSort
            $ Pi Explicit (relationOver 0)
            $ Pi Explicit (Bound 1)
            $ classApplied (Bound 2) (Bound 1)
    QuotientLift ->
        Pi Explicit domainSort
            $ Pi Explicit (relationOver 0)
            $ Pi Explicit typeSort
            $ Pi Explicit (Pi Explicit (Bound 2) (Bound 1))
            $ Pi Explicit respect
            $ Pi Explicit (classApplied (Bound 4) (Bound 3))
            $ Bound 3
    QuotientInduction ->
        Pi Explicit domainSort
            $ Pi Explicit (relationOver 0)
            $ Pi Explicit (Pi Explicit (classApplied (Bound 1) (Bound 0)) Prop)
            $ Pi Explicit (Pi Explicit (Bound 2) (Application Explicit (Bound 1) (elementApplied (Bound 3) (Bound 2) (Bound 0))))
            $ Pi Explicit (classApplied (Bound 3) (Bound 2))
            $ Application Explicit (Bound 2) (Bound 0)
    QuotientSound ->
        Pi Explicit domainSort
            $ Pi Explicit (relationOver 0)
            $ Pi Explicit (Bound 1)
            $ Pi Explicit (Bound 2)
            $ Pi Explicit (applyMany (Bound 2) [(Explicit, Bound 1), (Explicit, Bound 0)])
            $ identityApplied (classApplied (Bound 4) (Bound 3)) (elementApplied (Bound 4) (Bound 3) (Bound 2)) (elementApplied (Bound 4) (Bound 3) (Bound 1))
  where
    respect =
        Pi Explicit (Bound 3)
            $ Pi Explicit (Bound 4)
            $ Pi Explicit (applyMany (Bound 4) [(Explicit, Bound 1), (Explicit, Bound 0)])
            $ identityApplied (Bound 4) (Application Explicit (Bound 3) (Bound 2)) (Application Explicit (Bound 3) (Bound 1))

-- | the type of relations on the type at the given index: two elements and a proposition.
relationOver :: Int -> Term
relationOver carrier = Pi Explicit (Bound carrier) (Pi Explicit (Bound (carrier + 1)) Prop)

-- | the quotient of a carrier by a relation.
classApplied :: Term -> Term -> Term
classApplied carrier relation = applyMany (Quotient QuotientType) [(Explicit, carrier), (Explicit, relation)]

-- | the class of an element in the quotient of a carrier by a relation.
elementApplied :: Term -> Term -> Term -> Term
elementApplied carrier relation element = applyMany (Quotient QuotientMake) [(Explicit, carrier), (Explicit, relation), (Explicit, element)]

-- | the signature of the empty eliminator into a type of the given sort.
abortTypeOver :: Term -> Term
abortTypeOver domainSort = Pi Explicit domainSort (Pi Explicit Void (Bound 1))

primitiveOpType :: PrimOp -> Term
primitiveOpType operation = case operation of
    NatToInt -> unary (Global (DataRef (Identifier "Nat"))) int
    IntNeg -> unary int int
    FloatNeg -> unary float float
    IntAdd -> binary int int int
    IntSub -> binary int int int
    IntMul -> binary int int int
    IntPow -> binary int int int
    IntDiv -> binary int int int
    IntMod -> binary int int int
    IntEq -> binary int int bool
    IntNeq -> binary int int bool
    IntLt -> binary int int bool
    IntLe -> binary int int bool
    IntGt -> binary int int bool
    IntGe -> binary int int bool
    BoolEq -> binary bool bool bool
    FloatAdd -> binary float float float
    FloatSub -> binary float float float
    FloatMul -> binary float float float
    FloatDiv -> binary float float float
    FloatEq -> binary float float bool
    FloatLt -> binary float float bool
    FloatLe -> binary float float bool
    FloatGt -> binary float float bool
    FloatGe -> binary float float bool
    StringAppend -> binary charList charList charList
    StringEq -> binary charList charList bool
    CharEq -> binary char char bool
    IntToFloat -> unary int float
    FloatToInt -> unary float int
    FloatTruncate -> unary float int
    CharToInt -> unary char int
    IntToChar -> unary int char
    StringLength -> unary charList int
    StringToList -> unary charList charList
    ListToString -> unary charList charList
    IntToString -> unary int charList
    FloatToString -> unary float charList
    CharToString -> unary char charList
    FloatSqrt -> unary float float
    FloatSin -> unary float float
    FloatCos -> unary float float
    FloatExp -> unary float float
    FloatLog -> unary float float
    StringIndex -> binary charList int (Application Explicit (Global (DataRef (Identifier "Maybe"))) char)
    StringSlice -> binary charList int charList
    ArrayNew -> Pi Implicit typeSort (Pi Explicit int (Pi Explicit (Bound 1) (arrayOf (Bound 2))))
    ArrayLength -> Pi Implicit typeSort (Pi Explicit (arrayOf (Bound 0)) int)
    ArrayGet -> Pi Implicit typeSort (Pi Explicit (arrayOf (Bound 0)) (Pi Explicit int (Bound 2)))
    ArraySet -> Pi Implicit typeSort (Pi Explicit (arrayOf (Bound 0)) (Pi Explicit int (Pi Explicit (Bound 2) (arrayOf (Bound 3)))))
    IntFold ->
        Pi Implicit typeSort
            $ Pi Explicit int -- a
            $ Pi Explicit (Bound 1) -- n
            $ Pi Explicit (Pi Explicit int (Pi Explicit (Bound 3) (Bound 4))) -- z
            $ Bound 3 -- step
    IOPure -> Pi Implicit typeSort (Pi Explicit (Bound 0) (ioOf (Bound 1)))
    IOBind ->
        Pi Implicit typeSort
            $ Pi Implicit typeSort -- a
            $ Pi Explicit (ioOf (Bound 1)) -- b
            $ Pi Explicit (Pi Explicit (Bound 2) (ioOf (Bound 2)))
            $ ioOf (Bound 2)
    IOPutStr -> unary charList (ioOf unit)
    IOPutStrLn -> unary charList (ioOf unit)
    IOGetLine -> ioOf charList
    IOReadFile -> unary charList (ioOf charList)
    IOWriteFile -> binary charList charList (ioOf unit)
  where
    unary domain codomain = Pi Explicit domain codomain
    binary left right codomain = Pi Explicit left (Pi Explicit right codomain)
    int = PrimitiveType PTInt
    float = PrimitiveType PTFloat
    char = PrimitiveType PTChar
    bool = Global (DataRef (Identifier "Bool"))
    unit = Global (DataRef (Identifier "Unit"))
    ioOf = Application Explicit (PrimitiveType PTIO)
    arrayOf = Application Explicit (PrimitiveType PTArray)
