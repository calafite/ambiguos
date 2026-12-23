{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-07
-- modified: 2026-12-23

module Core.Check (
    CoreError (..),
    infer,
    check,
    inferSort,
    convertible,
    convertibleIn,
    weakHeadNormalize,
    shift,
    substituteTop,
) where

import AST (Identifier (..), Literal (..), PrimOp (..), PrimType (..), Visibility (..))
import Control.Monad (when)
import Control.Monad.State.Strict (StateT (..), evalStateT, get, put)
import Core.Check.Case (CaseOps (..), inferCase, reduceCase, termToStringLiteral)
import Core.Error (CoreError (..))
import Core.Syntax (CaseAlt (..), DataDecl (coreDataType), GlobalEnv (..), GlobalRef (..), Term (..), alternativeBody, globalTypeOf)
import Core.Term (applicationSpine, applyMany, isClosedCore, shift, substituteTop)
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe)
import Data.Set (Set)
import qualified Data.Set as Set
import LiteralSemantics (sameFloatForConversion)

initialFuel :: Int
initialFuel = 10000

type Normalize = StateT Int (Either CoreError)

runNormalize :: Normalize a -> Either CoreError a
runNormalize action = evalStateT action initialFuel

tick :: Normalize ()
tick = do
    fuel <- get
    when (fuel <= 0) (StateT (const (Left ConversionFuelExhausted)))
    put (fuel - 1)

whnf :: GlobalEnv -> Set Identifier -> Term -> Normalize Term
whnf env unfolding term =
    tick >> case term of
        Application v f a -> do
            f' <- whnf env unfolding f
            case f' of
                Lambda _ _ body -> whnf env unfolding (substituteTop a body)
                _ -> pure (Application v f' a)
        Let _ value body -> whnf env unfolding (substituteTop value body)
        Global (DefinitionRef name)
            | not (Set.member name unfolding)
            , Just definition <- Map.lookup name (globalDefinitions env) ->
                whnf env (Set.insert name unfolding) definition
        Case scrutinee motive alternatives -> do
            scrutinee' <- whnf env unfolding scrutinee
            case reduceCase env scrutinee' alternatives of
                Just reduced -> whnf env unfolding reduced
                Nothing -> pure (Case scrutinee' motive alternatives)
        _ -> pure term

whnfNoDelta :: GlobalEnv -> Term -> Normalize (Term, Bool)
whnfNoDelta env term =
    tick >> case term of
        Application v f a -> do
            (f', r1) <- whnfNoDelta env f
            case f' of
                Lambda _ _ body -> do
                    (res, _) <- whnfNoDelta env (substituteTop a body)
                    pure (res, True)
                _ -> pure (Application v f' a, r1)
        Let _ value body -> do
            (res, _) <- whnfNoDelta env (substituteTop value body)
            pure (res, True)
        Case scrutinee motive alternatives -> do
            scrutinee' <- whnf env Set.empty scrutinee
            case reduceCase env scrutinee' alternatives of
                Just reduced -> do
                    (res, _) <- whnfNoDelta env reduced
                    pure (res, True)
                Nothing -> pure (Case scrutinee motive alternatives, False)
        _ -> pure (term, False)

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

-- | the types of the local binders in scope, innermost first. nothing means
-- the scope is unknown, so no term in it may be shown to be a proof.
type Scope = Maybe [Term]

-- | enter a binder of the given domain.
enterBinder :: Term -> Scope -> Scope
enterBinder domain = fmap (domain :)

-- | compare two terms up to definitional equality and proof irrelevance.
-- the order is the one the reference checker uses: terms equal after reductions
-- that need no definition are accepted at once, then two proofs of one
-- proposition are accepted without looking inside them, and only then are
-- definitions unfolded and the structures compared.
conv :: GlobalEnv -> Scope -> Set Identifier -> Set Identifier -> Term -> Term -> Normalize Bool
conv env scope unfoldedL unfoldedR left right = do
    tick
    (l, reducedL) <- whnfNoDelta env left
    (r, reducedR) <- whnfNoDelta env right
    if sameCoreTerm l r
        then pure True
        else do
            proofs <- sameProposition env scope l r
            if proofs
                then pure True
                else convStructure env scope (unfoldedAfter reducedL unfoldedL) (unfoldedAfter reducedR unfoldedR) l r
  where
    unfoldedAfter reduced unfolded = if reduced then Set.empty else unfolded

-- | the structural part of conversion on terms already reduced without
-- definitions and already found different: literal text, congruence under one
-- head definition, delta unfolding and a congruence step. it never tries proof
-- irrelevance at its own top, since the caller has just done so; every
-- recursive comparison of a subterm goes back through the full wrapper.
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
        (l'', reducedL) <- whnfNoDelta env l'
        (r'', reducedR) <- whnfNoDelta env r'
        if sameCoreTerm l'' r''
            then pure True
            else convStructure env scope (if reducedL then Set.empty else nextL) (if reducedR then Set.empty else nextR) l'' r''

    structural = case (l, r) of
        (Lambda v1 d1 b1, Lambda v2 d2 b2) ->
            pure (v1 == v2) &&^ conv env scope Set.empty Set.empty d1 d2 &&^ conv env (enterBinder d1 scope) Set.empty Set.empty b1 b2
        (Pi v1 d1 b1, Pi v2 d2 b2) ->
            pure (v1 == v2) &&^ conv env scope Set.empty Set.empty d1 d2 &&^ conv env (enterBinder d1 scope) Set.empty Set.empty b1 b2
        (Application v1 f1 a1, Application v2 f2 a2) ->
            pure (v1 == v2) &&^ conv env scope Set.empty Set.empty f1 f2 &&^ conv env scope Set.empty Set.empty a1 a2
        (ByRun a, ByRun b) ->
            conv env scope Set.empty Set.empty a b
        (Case s1 m1 alts1, Case s2 m2 alts2) ->
            pure (length alts1 == length alts2)
                &&^ conv env scope Set.empty Set.empty s1 s2
                &&^ conv env scope Set.empty Set.empty m1 m2
                &&^ allM (uncurry sameAlt) (zip alts1 alts2)
        _ -> pure (sameCoreTerm l r)

    sameAlt alt1 alt2 = case (alt1, alt2) of
        (ConstructorAlt r1 c1 b1, ConstructorAlt r2 c2 b2)
            | r1 == r2 && c1 == c2 -> conv env Nothing unfoldedL unfoldedR b1 b2
        (LiteralAlt (LitFloat a) b1, LiteralAlt (LitFloat b) b2)
            | sameFloat a b -> conv env scope unfoldedL unfoldedR b1 b2
        (LiteralAlt l1 b1, LiteralAlt l2 b2)
            | l1 == l2 -> conv env scope unfoldedL unfoldedR b1 b2
        (DefaultAlt b1, DefaultAlt b2) -> conv env scope unfoldedL unfoldedR b1 b2
        (ReflAlt b1, ReflAlt b2) -> conv env scope unfoldedL unfoldedR b1 b2
        _ -> pure False

-- | decide whether two terms are proofs of one proposition.
-- the core derives everything itself: it infers the type of the left term in
-- the given scope, requires that type to live in the proposition sort by
-- inferring that sort, and requires the right term's inferred type to be
-- convertible with it. a type that cannot be inferred, data in a type, and a
-- proposition itself all answer no. an unknown scope has no known local, so
-- only terms that mention no local variable can be inferred in it, and any
-- other term has no type there. only an exhausted conversion budget is
-- reported as a failure.
sameProposition :: GlobalEnv -> Scope -> Term -> Term -> Normalize Bool
sameProposition env scope left right = do
    tick
    leftType <- inferOrUnknown env locals left
    case leftType of
        Nothing -> pure False
        Just proposition -> do
            isProposition <- liftCore (sortIsProposition env locals proposition)
            if not isProposition
                then pure False
                else do
                    rightType <- inferOrUnknown env locals right
                    case rightType of
                        Nothing -> pure False
                        Just other -> conv env (Just locals) Set.empty Set.empty proposition other
  where
    locals = fromMaybe [] scope

-- | infer a type, answering nothing when the term has none in this scope.
-- an exhausted budget still fails, because it says nothing about the term.
inferOrUnknown :: GlobalEnv -> [Term] -> Term -> Normalize (Maybe Term)
inferOrUnknown env locals term = case infer env locals term of
    Right inferred -> pure (Just inferred)
    Left ConversionFuelExhausted -> liftCore (Left ConversionFuelExhausted)
    Left _ -> pure Nothing

-- | tell whether the inferred sort of a type is the proposition sort.
-- a type without a sort answers no, and an exhausted budget fails.
sortIsProposition :: GlobalEnv -> [Term] -> Term -> Either CoreError Bool
sortIsProposition env locals ty = case inferSort env locals ty of
    Right sort -> Right (sort == Prop)
    Left ConversionFuelExhausted -> Left ConversionFuelExhausted
    Left _ -> Right False

-- | lift a core result into the conversion monad, keeping its failure.
liftCore :: Either CoreError a -> Normalize a
liftCore = either (StateT . const . Left) pure

-- | compare two floats exactly as definitional equality does, bit for bit.
sameFloat :: Double -> Double -> Bool
sameFloat = sameFloatForConversion

-- | compare core terms structurally, including distinct proposition and type sorts.
sameCoreTerm :: Term -> Term -> Bool
sameCoreTerm left right = case (left, right) of
    (Bound i, Bound j) -> i == j
    (Global a, Global b) -> a == b
    (Prop, Prop) -> True
    (Sort a, Sort b) -> a == b
    (Lambda v1 d1 b1, Lambda v2 d2 b2) -> v1 == v2 && sameCoreTerm d1 d2 && sameCoreTerm b1 b2
    (Application v1 f1 a1, Application v2 f2 a2) -> v1 == v2 && sameCoreTerm f1 f2 && sameCoreTerm a1 a2
    (Pi v1 d1 b1, Pi v2 d2 b2) -> v1 == v2 && sameCoreTerm d1 d2 && sameCoreTerm b1 b2
    (Let t1 v1 b1, Let t2 v2 b2) -> sameCoreTerm t1 t2 && sameCoreTerm v1 v2 && sameCoreTerm b1 b2
    (Literal (LitFloat a), Literal (LitFloat b)) -> sameFloat a b
    (Literal a, Literal b) -> a == b
    (PrimitiveType a, PrimitiveType b) -> a == b
    (PrimitiveOp a, PrimitiveOp b) -> a == b
    (Identity, Identity) -> True
    (Reflexivity, Reflexivity) -> True
    (J, J) -> True
    (Void, Void) -> True
    (Abort, Abort) -> True
    (ByRun a, ByRun b) -> sameCoreTerm a b
    (Case s1 m1 alts1, Case s2 m2 alts2) ->
        sameCoreTerm s1 s2
            && sameCoreTerm m1 m2
            && length alts1 == length alts2
            && and (zipWith sameCaseAlt alts1 alts2)
    _ -> False

sameCaseAlt :: CaseAlt -> CaseAlt -> Bool
sameCaseAlt left right = case (left, right) of
    (ConstructorAlt r1 c1 b1, ConstructorAlt r2 c2 b2) -> r1 == r2 && c1 == c2 && sameCoreTerm b1 b2
    (LiteralAlt (LitFloat a) b1, LiteralAlt (LitFloat b) b2) -> sameFloat a b && sameCoreTerm b1 b2
    (LiteralAlt l1 b1, LiteralAlt l2 b2) -> l1 == l2 && sameCoreTerm b1 b2
    (DefaultAlt b1, DefaultAlt b2) -> sameCoreTerm b1 b2
    (ReflAlt b1, ReflAlt b2) -> sameCoreTerm b1 b2
    _ -> False

-- | decide conversion of two closed terms. a free variable has no known type
-- here, so proof irrelevance never applies to a term that mentions one.
convertible :: GlobalEnv -> Term -> Term -> Either CoreError Bool
convertible env = convertibleIn env []

-- | decide conversion of two terms whose free variables have the given types,
-- innermost first. proofs of one proposition are interchangeable.
convertibleIn :: GlobalEnv -> [Term] -> Term -> Term -> Either CoreError Bool
convertibleIn env locals left right = runNormalize (conv env (Just locals) Set.empty Set.empty left right)

whnfPure :: GlobalEnv -> Term -> Either CoreError Term
whnfPure env term = runNormalize (whnf env Set.empty term)

-- | weak-head normal form under the global definitions.
weakHeadNormalize :: GlobalEnv -> Term -> Either CoreError Term
weakHeadNormalize = whnfPure

-- | infer a term's type in the local context. binders are checked by sort,
-- products use impredicative proposition formation, and failures remain explicit.
infer :: GlobalEnv -> [Term] -> Term -> Either CoreError Term
infer env locals term = case term of
    Bound i
        | i >= 0, i < length locals -> Right (shift (i + 1) 0 (locals !! i))
        | otherwise -> Left (UnboundBound i)
    Global name -> maybe (Left (UnboundGlobal name)) Right (globalTypeOf env name)
    Sort level
        | level >= -1 -> Right (Sort (level + 1))
        | otherwise -> Left (ExpectedSort term)
    Prop -> Right typeSort
    Pi _ domain codomain -> do
        domainSort <- inferSort env locals domain
        codomainSort <- inferSort env (domain : locals) codomain
        productSort domainSort codomainSort
    Lambda visibility domain body -> do
        _ <- inferSort env locals domain
        bodyType <- infer env (domain : locals) body
        pure (Pi visibility domain bodyType)
    Application visibility function argument -> do
        functionType <- infer env locals function >>= whnfPure env
        case functionType of
            Pi expected domain codomain -> do
                when (expected /= visibility) (Left (VisibilityMismatch expected visibility))
                checkArgument function domain
                pure (substituteTop argument codomain)
            _ -> Left (ExpectedPi functionType)
      where
        checkArgument applied domain = case (check env locals argument domain, applicationSpine applied) of
            (Left typeFailure, (J, [_, _])) -> maybe (Left typeFailure) (either (const (Left typeFailure)) Right . check env locals argument) (motiveIntoProposition domain)
            (outcome, _) -> outcome
    Let annotation value body -> do
        _ <- inferSort env locals annotation
        check env locals value annotation
        bodyType <- infer env (annotation : locals) body
        pure (substituteTop value bodyType)
    Literal literal -> case literal of
        LitInt _ -> Right (PrimitiveType PTInt)
        LitFloat _ -> Right (PrimitiveType PTFloat)
        LitChar _ -> Right (PrimitiveType PTChar)
        LitString _ -> do
            checkBuiltinData env (Identifier "List") (Pi Explicit typeSort typeSort)
            Right charList
    PrimitiveType PTIO -> Right (Pi Explicit typeSort typeSort)
    PrimitiveType PTArray -> Right (Pi Explicit typeSort typeSort)
    PrimitiveType _ -> Right typeSort
    PrimitiveOp operation -> do
        let opType = primitiveOpType operation
        mapM_ (\name -> maybe (Right ()) (checkBuiltinData env name) (expectedBuiltinKind name)) (Set.toList (Set.fromList (termDataRefs opType)))
        Right opType
    Identity -> Right identityType
    Reflexivity -> Right reflexivityType
    J -> Right jType
    Void -> Right typeSort
    Abort -> Right abortType
    ByRun body -> do
        when (not (isClosedCore body)) (Left (ByRunNotClosed body))
        let boolName = Identifier "Bool"
            boolType = Global (DataRef boolName)
            trueRef = ConstructorRef boolName (Identifier "True")
        checkBuiltinData env boolName typeSort
        case globalTypeOf env trueRef of
            Nothing -> Left (UnboundGlobal trueRef)
            Just trueTy -> do
                ok <- convertible env trueTy boolType
                when (not ok) (Left (TypeMismatch boolType trueTy))
        check env [] body boolType
        if any (sameCoreTerm body) (Map.elems (globalRunFacts env))
            then pure (identityApplied boolType body (Global trueRef))
            else Left (UnrecordedByRunFact body)
    Case scrutinee motive alternatives ->
        inferCase
            CaseOps{caseInfer = infer env, caseCheck = check env, caseWhnf = whnfPure env, caseConvertible = convertibleIn env}
            env
            locals
            scrutinee
            motive
            alternatives

-- | the type of a path eliminator motive, with the sort it ends in changed to the proposition sort.
-- the eliminator is sort polymorphic in its motive, because the equality type
-- is data in a type and a proof of it can move a proof as well as a value.
-- the motive is first checked against the ordinary type, and this one is only
-- tried when that fails. a motive type that does not end in the lowest type
-- sort has no such variant.
motiveIntoProposition :: Term -> Maybe Term
motiveIntoProposition motiveType = case motiveType of
    Pi visibility domain codomain -> Pi visibility domain <$> motiveIntoProposition codomain
    Sort level | level == -1 -> Just Prop
    _ -> Nothing

-- | infer the sort of a well-typed expression without identifying proposition
-- and type universes. non-sort types fail with an expected-sort error.
inferSort :: GlobalEnv -> [Term] -> Term -> Either CoreError Term
inferSort env locals term = do
    ty <- infer env locals term >>= whnfPure env
    case ty of
        Prop -> Right Prop
        Sort level | level >= -1 -> Right (Sort level)
        _ -> Left (ExpectedSort ty)

-- | form a product sort, using proposition as the lowest domain level.
-- malformed sort terms return the original expected-sort failure.
productSort :: Term -> Term -> Either CoreError Term
productSort _ Prop = Right Prop
productSort domainSort codomainSort = do
    domainLevel <- sortLevel domainSort
    codomainLevel <- sortLevel codomainSort
    pure (Sort (max domainLevel codomainLevel))

-- | extract a numeric universe level without conflating it with proposition sort.
sortLevel :: Term -> Either CoreError Int
sortLevel Prop = Right minBound
sortLevel (Sort level) | level >= -1 = Right level
sortLevel term = Left (ExpectedSort term)

-- | check a term against a type using type-universe cumulativity only.
check :: GlobalEnv -> [Term] -> Term -> Term -> Either CoreError ()
check env locals term expected = do
    actual <- infer env locals term
    accepted <- subtype actual
    when (not accepted) (Left (TypeMismatch expected actual))
  where
    subtype actual = do
        actualHead <- whnfPure env actual
        expectedHead <- whnfPure env expected
        case (actualHead, expectedHead) of
            (Prop, Prop) -> Right True
            (Prop, Sort _) -> Right False
            (Sort _, Prop) -> Right False
            (Sort a, Sort b) -> Right (a <= b)
            _ -> convertibleIn env locals actual expected

checkBuiltinData :: GlobalEnv -> Identifier -> Term -> Either CoreError ()
checkBuiltinData env name expectedKind = case Map.lookup name (globalDataDeclarations env) of
    Nothing -> Left (UnboundGlobal (DataRef name))
    Just decl -> do
        ok <- convertible env (coreDataType decl) expectedKind
        when (not ok) (Left (TypeMismatch expectedKind (coreDataType decl)))

expectedBuiltinKind :: Identifier -> Maybe Term
expectedBuiltinKind name = case name of
    Identifier "Nat" -> Just typeSort
    Identifier "Bool" -> Just typeSort
    Identifier "Unit" -> Just typeSort
    Identifier "List" -> Just (Pi Explicit typeSort typeSort)
    Identifier "Maybe" -> Just (Pi Explicit typeSort typeSort)
    _ -> Nothing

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

typeSort :: Term
typeSort = Sort (-1)

charList :: Term
charList = Application Explicit (Global (DataRef (Identifier "List"))) (PrimitiveType PTChar)

identityApplied :: Term -> Term -> Term -> Term
identityApplied ty left right =
    Application Explicit (Application Explicit (Application Explicit Identity ty) left) right

identityType, reflexivityType, jType, abortType :: Term
identityType = Pi Explicit typeSort (Pi Explicit (Bound 0) (Pi Explicit (Bound 1) typeSort))
reflexivityType =
    Pi Explicit typeSort
        $ Pi Explicit (Bound 0)
        $ identityApplied (Bound 1) (Bound 0) (Bound 0)
jType =
    Pi Explicit typeSort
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
abortType = Pi Explicit typeSort (Pi Explicit Void (Bound 1))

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
