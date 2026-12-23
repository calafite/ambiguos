{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-11-16
-- modified: 2026-12-23

module TypeChecker.Termination
    ( checkPositive
    , checkPositiveGroup
    , checkTerminationElab
    , checkInstanceTerminationElab
    , checkMutualTermination
    , checkMutualTerminationElab
    ) where

import AST
    ( CaseBranch (..)
    , Clause (..)
    , Expression (..)
    , Guard (..)
    , GuardedRhs (..)
    , Identifier (..)
    , Literal (..)
    , Pattern (..)
    , PrimOp (..)
    , Statement (..)
    , UniverseLevel (..)
    , Visibility (..)
    )
import Control.Monad (forM_, unless)
import Data.Maybe (fromMaybe)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import PatternMatch (compileClauses)
import Substitution (freeVariables, patternBindings, statementBindings)
import TypeChecker.Meta (stripLocated, unfoldApp)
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

checkPositiveGroup :: Context -> Set.Set Identifier -> Identifier -> Expression -> Elab ()
checkPositiveGroup context groupNames dataName = checkFields context groupNames
  where
    checkFields ctx names expr = case weakHeadNormalType ctx expr of
        Pi _ p field rest -> do
            checkStrictlyPositiveField ctx names field
            checkFields (extendContextType p field ctx) (shadow p names) rest
        _ -> pure ()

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
            let bodyCtx = extendContextType p (fromMaybe (Universe (UFixed 0)) mTy) ctx
            checkNoOccurrence bodyCtx (shadow p names) body
        Let p mTy d body -> do
            maybe (pure ()) (checkNoOccurrence ctx names) mTy
            checkNoOccurrence ctx names d
            let bodyCtx = extendContextType p (fromMaybe (Universe (UFixed 0)) mTy) ctx
            checkNoOccurrence bodyCtx (shadow p names) body
        Case target mMotive branches -> do
            checkNoOccurrence ctx names target
            maybe (pure ()) (\(p, mTy) -> checkNoOccurrence (extendContextType p (Universe (UFixed 0)) ctx) (shadow p names) mTy) mMotive
            mapM_ (checkBranch ctx names) branches
        Annotation term ty -> checkNoOccurrence ctx names term >> checkNoOccurrence ctx names ty
        Projection record _ -> checkNoOccurrence ctx names record
        RecordLiteral _ fields -> mapM_ (checkNoOccurrence ctx names . snd) fields
        Tuple elements -> mapM_ (checkNoOccurrence ctx names) elements
        Located _ inner -> checkNoOccurrence ctx names inner
        _ -> pure ()

    checkBranch ctx names (CaseBranch pat rhss wheres) =
        let bound = patternBindings pat ++ concatMap statementBindings wheres
            branchNames = foldr Set.delete names bound
            branchCtx = foldr (\b c -> extendContextType b (Universe (UFixed 0)) c) ctx bound
         in do
                mapM_ (checkWhereStatement branchCtx branchNames) wheres
                mapM_ (checkGuardedRhs branchCtx branchNames) rhss

    checkGuardedRhs ctx names (GuardedRhs guards body) = go ctx names guards
      where
        go c n [] = checkNoOccurrence c n body
        go c n (BoolGuard cond : rest) = checkNoOccurrence c n cond >> go c n rest
        go c n (PatGuard pat rhsExpr : rest) = do
            checkNoOccurrence c n rhsExpr
            let bound = patternBindings pat
                nextNames = foldr Set.delete n bound
                nextCtx = foldr (\b ctxAcc -> extendContextType b (Universe (UFixed 0)) ctxAcc) c bound
            go nextCtx nextNames rest

    checkWhereStatement ctx names stmt = case stmt of
        Definition _ _ mTy e ->
            maybe (pure ()) (checkNoOccurrence ctx names) mTy >> checkNoOccurrence ctx names e
        FunctionDefinition _ _ mTy clauses -> do
            maybe (pure ()) (checkNoOccurrence ctx names) mTy
            mapM_ (checkClause ctx names) clauses
        FunctionClause clause -> checkClause ctx names clause
        TypeSignature _ ty -> checkNoOccurrence ctx names ty
        _ -> pure ()

    checkClause ctx names (Clause _ pats rhss wheres) =
        let bound = concatMap patternBindings pats ++ concatMap statementBindings wheres
            clauseNames = foldr Set.delete names bound
            clauseCtx = foldr (\b c -> extendContextType b (Universe (UFixed 0)) c) ctx bound
         in do
                mapM_ (checkWhereStatement clauseCtx clauseNames) wheres
                mapM_ (checkGuardedRhs clauseCtx clauseNames) rhss

    shadow p names
        | p == Identifier "_" = names
        | otherwise = Set.delete p names

-- | Structural termination check.
--
-- Every variable in scope is related to the explicit parameter it was obtained
-- from: a parameter (or an alias of it) is 'NotLarger' than itself, and a
-- variable bound strictly inside a constructor pattern matched against such a
-- variable is 'StrictlySmaller'.  Each recursive call is summarised by the
-- relation of its explicit arguments to the parameters in the same positions,
-- and the definition is accepted when the calls decrease lexicographically for
-- some order of the argument positions.
data SizeRelation
    = StrictlySmaller
    | NotLarger
    deriving (Eq, Ord)

data Scope = Scope
    { scopeSizes :: Map.Map Identifier (Int, SizeRelation)
    , scopeBounded :: Set.Set Identifier
    , scopeShapes :: [(Expression, (Int, SizeRelation))]
    }

type RecursiveCall = [Maybe SizeRelation]

checkTermination :: Identifier -> Expression -> Either TypeError ()
checkTermination name definition
    | Set.notMember name (freeVariables definition) = pure ()
    | decreasesLexicographically (recursiveCalls name initialScope body) = pure ()
    | otherwise = Left (NonTerminatingDefinition name)
  where
    (parameters, body) = leadingParameters definition
    explicitParameters = [parameter | (Explicit, parameter) <- parameters]
    initialScope =
        Scope
            { scopeSizes = Map.fromList (zip explicitParameters (zip [0 ..] (repeat NotLarger)))
            , scopeBounded = Set.empty
            , scopeShapes = []
            }

leadingParameters :: Expression -> ([(Visibility, Identifier)], Expression)
leadingParameters expression = case expression of
    Located _ inner -> leadingParameters inner
    Annotation inner _ -> leadingParameters inner
    Lambda visibility parameter _ inner ->
        let (parameters, body) = leadingParameters inner
         in ((visibility, parameter) : parameters, body)
    _ -> ([], expression)

decreasesLexicographically :: [RecursiveCall] -> Bool
decreasesLexicographically [] = True
decreasesLexicographically calls = any descendsAt [0 .. maximum (map length calls) - 1]
  where
    relationAt position call = case drop position call of
        relation : _ -> relation
        [] -> Nothing
    descendsAt position =
        let relations = map (relationAt position) calls
            remaining = [call | call <- calls, relationAt position call /= Just StrictlySmaller]
         in all (/= Nothing) relations
                && elem (Just StrictlySmaller) relations
                && decreasesLexicographically remaining

unbind :: [Identifier] -> Scope -> Scope
unbind names scope =
    scope
        { scopeSizes = foldr Map.delete (scopeSizes scope) names
        , scopeBounded = foldr Set.delete (scopeBounded scope) names
        , scopeShapes = [shape | shape@(expression, _) <- scopeShapes scope, Set.disjoint (freeVariables expression) (Set.fromList names)]
        }

recursiveCalls :: Identifier -> Scope -> Expression -> [RecursiveCall]
recursiveCalls name scope expression = case expression of
    Located _ inner -> recursiveCalls name scope inner
    Variable identifier
        | identifier == name -> [[]]
        | otherwise -> []
    Application _ _ _ ->
        let (headExpression, spine) = unfoldApp expression
            argumentCalls = concatMap (recursiveCalls name scope . snd) spine
         in case headExpression of
                Variable identifier
                    | identifier == name ->
                        zipWith (argumentRelation scope) [0 ..] [argument | (Explicit, argument) <- spine] : argumentCalls
                _ -> recursiveCalls name scope headExpression ++ argumentCalls
    Lambda _ parameter parameterType inner ->
        maybe [] (recursiveCalls name scope) parameterType ++ under [parameter] inner
    Pi _ parameter domain codomain ->
        recursiveCalls name scope domain ++ under [parameter] codomain
    Let binder binderType bound inner ->
        maybe [] (recursiveCalls name scope) binderType
            ++ recursiveCalls name scope bound
            ++ if binder == name then [] else recursiveCalls name (aliasScope binder bound scope) inner
    Case target motive branches ->
        recursiveCalls name scope target
            ++ maybe [] (\(binder, motiveType) -> under [binder] motiveType) motive
            ++ concatMap (branchCalls name scope target) branches
    Annotation term annotation -> recursiveCalls name scope term ++ recursiveCalls name scope annotation
    Projection record _ -> recursiveCalls name scope record
    RecordLiteral _ fields -> concatMap (recursiveCalls name scope . snd) fields
    Tuple elements -> concatMap (recursiveCalls name scope) elements
    Universe _ -> []
    Literal _ -> []
    PrimType _ -> []
    PrimOp _ -> []
    Identity -> []
    Reflexivity -> []
    J -> []
    Quotient _ -> []
    VoidType -> []
    Abort -> []
    ByRun inner -> recursiveCalls name scope inner
    Hole _ -> []
    MetaVar _ -> []
  where
    under binders inner
        | name `elem` binders = []
        | otherwise = recursiveCalls name (unbind binders scope) inner

aliasScope :: Identifier -> Expression -> Scope -> Scope
aliasScope binder bound scope =
    let cleared = unbind [binder] scope
     in case stripLocated bound of
            Variable source
                | Just size <- Map.lookup source (scopeSizes scope) ->
                    cleared
                        { scopeSizes = Map.insert binder size (scopeSizes cleared)
                        , scopeBounded =
                            if Set.member source (scopeBounded scope)
                                then Set.insert binder (scopeBounded cleared)
                                else scopeBounded cleared
                        }
            _ -> cleared

argumentSourceRelation :: Scope -> Expression -> Maybe (Int, SizeRelation)
argumentSourceRelation scope argument = case stripLocated argument of
    Variable variable ->
        Map.lookup variable (scopeSizes scope)
    Application Explicit function (Literal (LitInt decrement))
        | Application Explicit (PrimOp IntSub) minuend <- stripLocated function
        , Variable variable <- stripLocated minuend
        , decrement >= 1
        , Just (origin, _) <- Map.lookup variable (scopeSizes scope)
        , Set.member variable (scopeBounded scope) ->
            Just (origin, StrictlySmaller)
    other ->
        case [(origin, relation) | (shape, (origin, relation)) <- scopeShapes scope, shape == explicitShape other] of
            match : _ -> Just match
            [] -> Nothing

argumentRelation :: Scope -> Int -> Expression -> Maybe SizeRelation
argumentRelation scope position argument = case argumentSourceRelation scope argument of
    Just (origin, relation) | origin == position -> Just relation
    _ -> Nothing

-- | An expression with source locations and non-explicit arguments removed, so
-- that a constructor application can be compared with the pattern it rebuilds.
explicitShape :: Expression -> Expression
explicitShape expression = case stripLocated expression of
    Application Explicit function argument -> Application Explicit (explicitShape function) (explicitShape argument)
    Application _ function _ -> explicitShape function
    other -> other

patternShape :: Pattern -> Maybe Expression
patternShape pattern = case pattern of
    PatVar variable -> Just (Variable variable)
    PatAs variable _ -> Just (Variable variable)
    PatCon constructor arguments -> foldl (Application Explicit) (Variable constructor) <$> traverse patternShape arguments
    PatLit literal -> Just (Literal literal)
    PatWild -> Nothing
    PatTuple _ -> Nothing
    PatList _ -> Nothing

branchCalls :: Identifier -> Scope -> Expression -> CaseBranch -> [RecursiveCall]
branchCalls name scope target (CaseBranch pattern rhss wheres)
    | name `elem` patternBindings pattern = []
    | name `elem` whereNames = []
    | otherwise = whereCalls ++ concatMap (guardedCalls name bodyScope) rhss
  where
    whereNames = concatMap statementBindings wheres
    bodyScope = unbind whereNames (boundedScope target pattern (matchScope target pattern scope))
    whereCalls = concatMap (whereStatementCalls name bodyScope) wheres

whereStatementCalls :: Identifier -> Scope -> Statement -> [RecursiveCall]
whereStatementCalls name scope statement = case statement of
    Definition _ defName _ bodyExpr
        | defName == name -> []
        | otherwise ->
            let (params, inner) = leadingParameters bodyExpr
                localNames = map snd params
             in if name `elem` localNames
                    then []
                    else recursiveCalls name (unbind localNames scope) inner
    FunctionDefinition _ fnName mType clauses
        | fnName == name -> []
        | otherwise ->
            let compiled = compileClauses mType clauses
                (params, inner) = leadingParameters compiled
                localNames = map snd params
             in if name `elem` localNames
                    then []
                    else recursiveCalls name (unbind localNames scope) inner
    FunctionClause clause ->
        whereStatementCalls name scope (FunctionDefinition False (clauseName clause) Nothing [clause])
    _ -> []

guardedCalls :: Identifier -> Scope -> GuardedRhs -> [RecursiveCall]
guardedCalls name scope (GuardedRhs guards body) = go scope guards
  where
    go current [] = recursiveCalls name current body
    go current (BoolGuard condition : rest) = recursiveCalls name current condition ++ go current rest
    go current (PatGuard pattern bound : rest) =
        recursiveCalls name current bound
            ++ if name `elem` patternBindings pattern
                then []
                else go (unbind (patternBindings pattern) current) rest

matchScope :: Expression -> Pattern -> Scope -> Scope
matchScope target pattern scope =
    let cleared = unbind (patternBindings pattern) scope
     in case stripLocated target of
            Variable variable
                | Just size <- Map.lookup variable (scopeSizes scope) ->
                    cleared
                        { scopeSizes = foldr (uncurry Map.insert) (scopeSizes cleared) (patternSizes size pattern)
                        , scopeShapes = [(shape, size) | PatCon _ _ <- [pattern], Just shape <- [patternShape pattern]] ++ scopeShapes cleared
                        }
            _ -> cleared

patternSizes :: (Int, SizeRelation) -> Pattern -> [(Identifier, (Int, SizeRelation))]
patternSizes size@(origin, _) pattern = case pattern of
    PatVar variable -> [(variable, size)]
    PatAs variable inner -> (variable, size) : patternSizes size inner
    PatCon _ arguments -> strictly arguments
    PatTuple elements -> strictly elements
    PatList elements -> strictly elements
    PatWild -> []
    PatLit _ -> []
  where
    strictly patterns = [(variable, (origin, StrictlySmaller)) | variable <- concatMap patternBindings patterns]

-- | In the branch where an integer comparison shows that a variable is bounded
-- below, subtracting a positive literal from it is a well-founded decrease.
boundedScope :: Expression -> Pattern -> Scope -> Scope
boundedScope target pattern scope = case (stripLocated target, pattern) of
    (Application Explicit function (Literal (LitInt _)), PatCon (Identifier outcome) [])
        | Application Explicit (PrimOp comparison) compared <- stripLocated function
        , Variable variable <- stripLocated compared
        , (comparison, outcome) `elem` [(IntLe, "False"), (IntLt, "False"), (IntGt, "True"), (IntGe, "True")] ->
            scope{scopeBounded = Set.insert variable (scopeBounded scope)}
    _ -> scope

checkTerminationElab :: Identifier -> Expression -> Elab ()
checkTerminationElab nm b = case checkTermination nm b of
    Left err -> throwError err
    Right () -> pure ()

data SizeMatrix = SizeMatrix !Int !Int !(Map.Map (Int, Int) SizeRelation)
    deriving (Eq, Ord)

bestRelation :: SizeRelation -> SizeRelation -> SizeRelation
bestRelation StrictlySmaller _ = StrictlySmaller
bestRelation _ StrictlySmaller = StrictlySmaller
bestRelation NotLarger NotLarger = NotLarger

composeMatrix :: SizeMatrix -> SizeMatrix -> SizeMatrix
composeMatrix (SizeMatrix r k e1) (SizeMatrix _ c e2) =
    SizeMatrix r c $
        Map.fromList
            [ ((p, q), foldr1 bestRelation rels)
            | p <- [0 .. r - 1]
            , q <- [0 .. c - 1]
            , let rels =
                    [ combineRel r1 r2
                    | mid <- [0 .. k - 1]
                    , Just r1 <- [Map.lookup (p, mid) e1]
                    , Just r2 <- [Map.lookup (mid, q) e2]
                    ]
            , not (null rels)
            ]
  where
    combineRel StrictlySmaller _ = StrictlySmaller
    combineRel _ StrictlySmaller = StrictlySmaller
    combineRel NotLarger NotLarger = NotLarger

-- | Size-change termination (Lee-Jones-Ben-Amram) for a mutually recursive
-- clique of definitions.
checkMutualTermination :: [(Bool, Identifier, Expression)] -> Either TypeError ()
checkMutualTermination defs = do
    let parsedDefs =
            [ (isPartial, name, explicitParams, body)
            | (isPartial, name, expr) <- defs
            , let (params, body) = leadingParameters expr
                  explicitParams = [p | (Explicit, p) <- params]
            ]
        arities = Map.fromList [(name, length explicitParams) | (_, name, explicitParams, _) <- parsedDefs]
        initialEdges =
            Set.fromList $
                concatMap
                    (\(_, caller, explicitParams, body) ->
                        let callerArity = length explicitParams
                            initialScope =
                                Scope
                                    { scopeSizes = Map.fromList (zip explicitParams (zip [0 ..] (repeat NotLarger)))
                                    , scopeBounded = Set.empty
                                    , scopeShapes = []
                                    }
                         in callEdges arities caller callerArity initialScope body
                    )
                    parsedDefs
        closedEdges = closeEdges initialEdges
    forM_ parsedDefs $ \(isPartial, name, _, _) ->
        unless isPartial $
            let selfLoops =
                    [ matrix
                    | (src, dst, matrix) <- Set.toList closedEdges
                    , src == name
                    , dst == name
                    , composeMatrix matrix matrix == matrix
                    ]
                hasDecrease (SizeMatrix rows _ entries) =
                    any
                        (\i -> Map.lookup (i, i) entries == Just StrictlySmaller)
                        [0 .. rows - 1]
             in unless (all hasDecrease selfLoops) $
                    Left (NonTerminatingDefinition name)

closeEdges :: Set.Set (Identifier, Identifier, SizeMatrix) -> Set.Set (Identifier, Identifier, SizeMatrix)
closeEdges initial = go initial
  where
    go current =
        let edgeList = Set.toList current
            composed =
                Set.fromList
                    [ (f, h, composeMatrix m1 m2)
                    | (f, g, m1) <- edgeList
                    , (g', h, m2) <- edgeList
                    , g == g'
                    ]
            next = Set.union current composed
         in if Set.size next == Set.size current
                then current
                else go next

callEdges :: Map.Map Identifier Int -> Identifier -> Int -> Scope -> Expression -> [(Identifier, Identifier, SizeMatrix)]
callEdges arities caller callerArity scope expression = case expression of
    Located _ inner -> callEdges arities caller callerArity scope inner
    Variable identifier ->
        case Map.lookup identifier arities of
            Just calleeArity -> [(caller, identifier, SizeMatrix callerArity calleeArity Map.empty)]
            Nothing -> []
    Application _ _ _ ->
        let (headExpression, spine) = unfoldApp expression
            argumentEdges = concatMap (callEdges arities caller callerArity scope . snd) spine
         in case headExpression of
                Variable callee
                    | Just calleeArity <- Map.lookup callee arities ->
                        let explicitArgs = [argument | (Explicit, argument) <- spine]
                            entries =
                                if length explicitArgs >= calleeArity
                                    then
                                        Map.fromListWith
                                            bestRelation
                                            [ ((origin, q), rel)
                                            | (q, argument) <- zip [0 .. calleeArity - 1] explicitArgs
                                            , Just (origin, rel) <- [argumentSourceRelation scope argument]
                                            ]
                                    else Map.empty
                         in (caller, callee, SizeMatrix callerArity calleeArity entries) : argumentEdges
                _ -> callEdges arities caller callerArity scope headExpression ++ argumentEdges
    Lambda _ parameter parameterType inner ->
        maybe [] (callEdges arities caller callerArity scope) parameterType
            ++ callEdges (Map.delete parameter arities) caller callerArity (unbind [parameter] scope) inner
    Pi _ parameter domain codomain ->
        callEdges arities caller callerArity scope domain
            ++ callEdges (Map.delete parameter arities) caller callerArity (unbind [parameter] scope) codomain
    Let binder binderType bound inner ->
        maybe [] (callEdges arities caller callerArity scope) binderType
            ++ callEdges arities caller callerArity scope bound
            ++ callEdges (Map.delete binder arities) caller callerArity (aliasScope binder bound scope) inner
    Case target motive branches ->
        callEdges arities caller callerArity scope target
            ++ maybe [] (\(binder, motiveType) -> callEdges (Map.delete binder arities) caller callerArity (unbind [binder] scope) motiveType) motive
            ++ concatMap (branchEdges arities caller callerArity scope target) branches
    Annotation term annotation ->
        callEdges arities caller callerArity scope term
            ++ callEdges arities caller callerArity scope annotation
    Projection record _ -> callEdges arities caller callerArity scope record
    RecordLiteral _ fields -> concatMap (callEdges arities caller callerArity scope . snd) fields
    Tuple elements -> concatMap (callEdges arities caller callerArity scope) elements
    _ -> []

branchEdges :: Map.Map Identifier Int -> Identifier -> Int -> Scope -> Expression -> CaseBranch -> [(Identifier, Identifier, SizeMatrix)]
branchEdges arities caller callerArity scope target (CaseBranch pattern rhss wheres) =
    whereEdges ++ concatMap (guardedEdges arities' caller callerArity bodyScope) rhss
  where
    patVars = patternBindings pattern
    whereNames = concatMap statementBindings wheres
    arities' = foldr Map.delete arities (patVars ++ whereNames)
    bodyScope = unbind whereNames (boundedScope target pattern (matchScope target pattern scope))
    whereEdges = concatMap (whereStatementEdges arities' caller callerArity bodyScope) wheres

whereStatementEdges :: Map.Map Identifier Int -> Identifier -> Int -> Scope -> Statement -> [(Identifier, Identifier, SizeMatrix)]
whereStatementEdges arities caller callerArity scope statement = case statement of
    Definition _ _ _ bodyExpr ->
        let (params, inner) = leadingParameters bodyExpr
            localNames = map snd params
         in callEdges (foldr Map.delete arities localNames) caller callerArity (unbind localNames scope) inner
    FunctionDefinition _ _ mType clauses ->
        let compiled = compileClauses mType clauses
            (params, inner) = leadingParameters compiled
            localNames = map snd params
         in callEdges (foldr Map.delete arities localNames) caller callerArity (unbind localNames scope) inner
    FunctionClause clause ->
        whereStatementEdges arities caller callerArity scope (FunctionDefinition False (clauseName clause) Nothing [clause])
    _ -> []

guardedEdges :: Map.Map Identifier Int -> Identifier -> Int -> Scope -> GuardedRhs -> [(Identifier, Identifier, SizeMatrix)]
guardedEdges arities caller callerArity scope (GuardedRhs guards body) = go arities scope guards
  where
    go currArities current [] = callEdges currArities caller callerArity current body
    go currArities current (BoolGuard condition : rest) =
        callEdges currArities caller callerArity current condition ++ go currArities current rest
    go currArities current (PatGuard pattern bound : rest) =
        let patVars = patternBindings pattern
         in callEdges currArities caller callerArity current bound
                ++ go (foldr Map.delete currArities patVars) (unbind patVars current) rest

-- | Termination of an instance whose methods use the instance itself.
--
-- The methods are checked as a mutually recursive clique: a projection of a
-- field out of the instance being defined (@(==) {{self}} x y@) becomes a call
-- to that field's method, so @a /= b = not (a == b)@ calls @==@ and
-- @xs == ys@ on smaller lists is a decreasing call. Any other use of the
-- instance, such as passing the whole dictionary to a function, counts as a
-- call to every method with no size information, which rejects it whenever it
-- can lead back to the method it occurs in.
checkInstanceTerminationElab ::
    Identifier ->
    Map.Map Identifier Identifier ->
    [(Identifier, Expression)] ->
    Elab ()
checkInstanceTerminationElab instanceName projections methods =
    checkMutualTerminationElab (dictionaryDefinition : methodDefinitions)
  where
    methodName (Identifier field) = Identifier (unIdentifier instanceName <> "#" <> field)
    dictionaryDefinition =
        (False, instanceName, Tuple [Variable (methodName field) | (field, _) <- methods])
    methodDefinitions =
        [(False, methodName field, selfCalls body) | (field, body) <- methods]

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

checkMutualTerminationElab :: [(Bool, Identifier, Expression)] -> Elab ()
checkMutualTerminationElab defs = case checkMutualTermination defs of
    Left err -> throwError err
    Right () -> pure ()
