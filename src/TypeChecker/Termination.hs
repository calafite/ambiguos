{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-11-16
-- modified: 2026-12-24

module TypeChecker.Termination
    ( checkPositive
    , checkPositiveGroup
    , checkTerminationElab
    , checkInstanceTerminationElab
    , checkMutualTerminationElab
    ) where

import AST
    ( CaseBranch (..)
    , Clause (..)
    , Expression (..)
    , Guard (..)
    , GuardedRhs (..)
    , Identifier (..)
    , Statement (..)
    , typeLevelAt
    , Visibility (..)
    )
import Control.Monad (forM_, unless)
import Data.Maybe (fromMaybe, listToMaybe)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Substitution (freeVariables)
import TypeChecker.Meta (stripLocated, unfoldApp)
import TypeChecker.RecursionFailure (RecursionFailure (..))
import TypeChecker.RecursiveCalls (CallSite (..), Member (..), callMatrix, memberCalls, readMember, rejectedArguments)
import TypeChecker.RecursiveFields (dataSizes)
import TypeChecker.SizeChange (loopsWithoutDecrease, makesSmaller, relationsAtSamePositions, withoutLexicographicOrder)
import TypeChecker.Types
    ( Context (..)
    , Elab
    , TypeError (..)
    , extendContextType
    , throwError
    , weakHeadNormalType
    )

-- | Strict positivity check for a constructor type.
--
-- The outer Pi telescope is the constructor's list of fields, so a recursive
-- type is allowed there: @Succ :: Nat -> Nat@ is the canonical example.  Pi
-- types nested inside a field are actual function types, however, and their
-- domains are negative: @Bad :: (Bad -> Int) -> Bad@ must be rejected.
checkPositive :: Context -> Identifier -> Expression -> Elab ()
checkPositive context dataName =
    checkPositiveGroup context (Set.singleton dataName) dataName

{- | checks strict positivity of a constructor type against every name of a mutual group.
a constructor field is read through the weak-head form of its type, and a computation that is
stuck on a variable is inspected as written instead of being unfolded again, so a recursive
function applied to a bound variable cannot make the check run forever. the result of the
constructor is checked last: no name of the group may occur in its arguments.
-}
checkPositiveGroup :: Context -> Set.Set Identifier -> Identifier -> Expression -> Elab ()
checkPositiveGroup context groupNames dataName = checkFields context groupNames
  where
    checkFields ctx names expr = case weakHeadNormalType ctx expr of
        Pi _ p field rest -> do
            checkStrictlyPositiveField ctx names field
            checkFields (extendContextType p field ctx) (shadow p names) rest
        result -> checkResultArguments names result

    {- | refuses a result type that mentions the group inside its arguments.
    such a constructor states an equation between an index and the datatype that is being
    declared, so the datatype would occur in its own definition where no positivity rule looks,
    and an axiom that identifies types turns it into a paradox. the arguments are read as
    written, as the reference checker does: a definition cannot mention a datatype that is
    declared after it, so unfolding never brings the name in. -}
    checkResultArguments names result =
        forM_ (map snd (snd (unfoldApp result))) $ \argument ->
            forM_ (Set.lookupMin (Set.intersection names (freeVariables argument))) $ \occurring ->
                throwError (DatatypeInResultArgument dataName occurring)

    checkStrictlyPositiveField ctx names field =
        let whnfField = weakHeadNormalType ctx field
         in case whnfField of
                Pi _ p dom codom -> do
                    checkNoOccurrence ctx names dom
                    checkStrictlyPositiveField (extendContextType p dom ctx) (shadow p names) codom
                _ -> case unfoldApp whnfField of
                    (Variable ident, args)
                        | Set.member ident names ->
                            mapM_ (checkNoOccurrence ctx names . snd) args
                    _ -> checkNoOccurrence ctx names whnfField

    checkNoOccurrence ctx names expr = case weakHeadNormalType ctx expr of
        Variable ident
            | Set.member ident names -> throwError (NonStrictlyPositive dataName ident)
        Application _ f a -> checkNoOccurrence ctx names f >> checkNoOccurrence ctx names a
        Pi _ p dom codom -> do
            checkNoOccurrence ctx names dom
            checkNoOccurrence (extendContextType p dom ctx) (shadow p names) codom
        Lambda _ p mTy body -> do
            maybe (pure ()) (checkNoOccurrence ctx names) mTy
            let bodyCtx = extendContextType p (fromMaybe (Universe (typeLevelAt 1)) mTy) ctx
            checkNoOccurrence bodyCtx (shadow p names) body
        Let p mTy d body -> do
            maybe (pure ()) (checkNoOccurrence ctx names) mTy
            checkNoOccurrence ctx names d
            let bodyCtx = extendContextType p (fromMaybe (Universe (typeLevelAt 1)) mTy) ctx
            checkNoOccurrence bodyCtx (shadow p names) body
        stuck@(Case{}) -> checkStuckOccurrence names stuck
        Annotation term ty -> checkNoOccurrence ctx names term >> checkNoOccurrence ctx names ty
        Projection record _ -> checkNoOccurrence ctx names record
        RecordLiteral _ fields -> mapM_ (checkNoOccurrence ctx names . snd) fields
        Tuple elements -> mapM_ (checkNoOccurrence ctx names) elements
        Located _ inner -> checkNoOccurrence ctx names inner
        _ -> pure ()

    -- | a stuck case came from a definition that could not be reduced, so it is read as written: unfolding the recursive calls inside its branches would never end.
    checkStuckOccurrence names stuck =
        case Set.toList (Set.intersection names (freeVariables stuck)) of
            [] -> pure ()
            ident : _ -> throwError (NonStrictlyPositive dataName ident)

    shadow p names
        | p == Identifier "_" = names
        | otherwise = Set.delete p names

-- | a definition as the termination check reads it: whether it is partial, its name, its declared type and its elaborated body.
type RecursiveDefinition = (Bool, Identifier, Expression, Expression)

{- | the termination of one definition, given its declared type and its elaborated body.
a definition that never names itself is accepted. otherwise its calls must decrease
lexicographically in some order of its explicit parameters, where only a value of a datatype or an
integer can be smaller than another one.
-}
checkTerminationElab :: Context -> Identifier -> Expression -> Expression -> Elab ()
checkTerminationElab context name declaredType definition =
    unless (Set.notMember name (freeVariables definition)) $
        forM_ (listToMaybe (withoutLexicographicOrder relationsOf calls)) $ \call ->
            throwError (NonTerminatingDefinition name (Just (recursionFailure call)))
  where
    sizes = dataSizes context
    member = readMember context name declaredType definition
    calls = memberCalls sizes [member] member
    relationsOf = relationsAtSamePositions . callMatrix sizes member

{- | the termination of a mutual group, by the size-change principle.
a partial member may loop, but its calls still count for the members that must end. the context must
not hold a value for a member.
-}
checkMutualTerminationElab :: Context -> [RecursiveDefinition] -> Elab ()
checkMutualTerminationElab context definitions =
    forM_ [member | (False, member) <- members, Set.member (memberName member) looping] $ \member ->
        throwError (NonTerminatingDefinition (memberName member) (recursionFailure <$> blamedCall member))
  where
    sizes = dataSizes context
    members = [(isPartial, readMember context name declaredType body) | (isPartial, name, declaredType, body) <- definitions]
    group = map snd members
    calls = [(member, memberCalls sizes group member) | member <- group]
    looping =
        loopsWithoutDecrease
            [ (memberName caller, callCallee call, callMatrix sizes caller call)
            | (caller, callerCalls) <- calls
            , call <- callerCalls
            ]
    blamedCall member =
        let own = concat [callerCalls | (caller, callerCalls) <- calls, memberName caller == memberName member]
         in listToMaybe (filter (not . makesSmaller . callMatrix sizes member) own ++ own)

-- | what to tell the user about a call that cannot be justified.
recursionFailure :: CallSite -> RecursionFailure
recursionFailure call = RecursionFailure{failureCallee = callCallee call, failureArguments = rejectedArguments call}

-- | Termination of an instance whose methods use the instance itself.
--
-- The methods are checked as a mutually recursive clique: a projection of a
-- field out of the instance being defined (@(==) {{self}} x y@) becomes a call
-- to that field's method, so @a /= b = not (a == b)@ calls @==@ and
-- @xs == ys@ on smaller lists is a decreasing call. Any other use of the
-- instance, such as passing the whole dictionary to a function, counts as a
-- call to every method with no size information, which rejects it whenever it
-- can lead back to the method it occurs in. A method is read with the type of
-- its field at the instance, in the context of the binders of the instance.
checkInstanceTerminationElab ::
    Context ->
    Identifier ->
    Map.Map Identifier Identifier ->
    Expression ->
    [(Identifier, Expression, Expression)] ->
    Elab ()
checkInstanceTerminationElab context instanceName projections instanceType methods =
    checkMutualTerminationElab context (dictionaryDefinition : methodDefinitions)
  where
    methodName (Identifier field) = Identifier (unIdentifier instanceName <> "#" <> field)
    dictionaryDefinition =
        (False, instanceName, instanceType, Tuple [Variable (methodName field) | (field, _, _) <- methods])
    methodDefinitions =
        [(False, methodName field, methodType, selfCalls body) | (field, methodType, body) <- methods]

    selfCalls expression = case expression of
        Application {}
            | (Variable projection, spine) <- unfoldApp expression
            , Just field <- Map.lookup projection projections
            , (_, (Instance, dictionary) : rest) <- break ((== Instance) . fst) spine
            , (Variable dictionaryHead, _) <- unfoldApp (stripLocated dictionary)
            , dictionaryHead == instanceName ->
                foldl
                    (\function (visibility, argument) -> Application visibility function (selfCalls argument))
                    (Variable (methodName field))
                    rest
        Application visibility function argument -> Application visibility (selfCalls function) (selfCalls argument)
        Located location inner -> Located location (selfCalls inner)
        Lambda visibility parameter parameterType inner -> Lambda visibility parameter (fmap selfCalls parameterType) (selfCalls inner)
        Pi visibility parameter domain codomain -> Pi visibility parameter (selfCalls domain) (selfCalls codomain)
        Let binder binderType bound inner -> Let binder (fmap selfCalls binderType) (selfCalls bound) (selfCalls inner)
        Case target motive branches ->
            Case (selfCalls target) (fmap (fmap selfCalls) motive) (map selfCallsBranch branches)
        Annotation term annotation -> Annotation (selfCalls term) (selfCalls annotation)
        Projection record field -> Projection (selfCalls record) field
        RecordLiteral name fields -> RecordLiteral name [(field, selfCalls value) | (field, value) <- fields]
        Tuple elements -> Tuple (map selfCalls elements)
        other -> other

    selfCallsBranch (CaseBranch pattern rhss wheres) =
        CaseBranch
            pattern
            [GuardedRhs (map selfCallsGuard guards) (selfCalls body) | GuardedRhs guards body <- rhss]
            (map selfCallsStatement wheres)

    selfCallsStatement stmt = case stmt of
        Definition partial name mType expr ->
            Definition partial name (fmap selfCalls mType) (selfCalls expr)
        FunctionDefinition partial name mType clauses ->
            FunctionDefinition partial name (fmap selfCalls mType) (map selfCallsClause clauses)
        FunctionClause clause ->
            FunctionClause (selfCallsClause clause)
        TypeSignature name ty ->
            TypeSignature name (selfCalls ty)
        Evaluation expr ->
            Evaluation (selfCalls expr)
        other -> other

    selfCallsClause (Clause name pats rhss ws) =
        Clause
            name
            pats
            [GuardedRhs (map selfCallsGuard guards) (selfCalls body) | GuardedRhs guards body <- rhss]
            (map selfCallsStatement ws)

    selfCallsGuard guard = case guard of
        BoolGuard condition -> BoolGuard (selfCalls condition)
        PatGuard pattern bound -> PatGuard pattern (selfCalls bound)
