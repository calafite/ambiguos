{-# LANGUAGE OverloadedStrings #-}

module TypeChecker.Termination
    ( checkPositive
    , checkTerminationElab
    ) where

import AST
    ( CaseBranch (..)
    , Expression (..)
    , Guard (..)
    , GuardedRhs (..)
    , Identifier (..)
    , Literal (..)
    , Pattern (..)
    , PrimOp (..)
    , Visibility (..)
    )
import Evaluation (evaluateWeakHeadNormalForm)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Substitution (freeVariables, patternBindings, statementBindings)
import Substitution.FreeVariables (freeVariablesStmt)
import TypeChecker.Meta (stripLocated, unfoldApp)
import TypeChecker.Types
    ( Context (..)
    , Elab
    , TypeError (..)
    , throwError
    )

-- | Strict positivity check for a constructor type.
--
-- The outer Pi telescope is the constructor's list of fields, so a recursive
-- type is allowed there: @Succ :: Nat -> Nat@ is the canonical example.  Pi
-- types nested inside a field are actual function types, however, and their
-- domains are negative: @Bad :: (Bad -> Int) -> Bad@ must be rejected.
checkPositive :: Context -> Identifier -> Expression -> Elab ()
checkPositive context dataName expr = checkFields expr
  where
    env = contextEnv context
    checkFields (Pi _ _ field rest) = checkPositiveField field >> checkFields rest
    checkFields _ = pure ()

    checkPositiveField = goPositive

    goPositive expression = case evaluateWeakHeadNormalForm env expression of
        Variable ident
            | ident == dataName -> pure ()
        Pi _ _ dom codom -> goNegative dom >> goPositive codom
        Application _ f a ->
            goPositive f >> goPositive a
        Lambda _ _ _ body -> goPositive body
        Let _ _ d b -> goPositive d >> goPositive b
        Case t _mMotive branches ->
            goPositive t >> mapM_ checkBranch branches
          where
            checkBranch (CaseBranch _ rhss _) =
                mapM_ (goPositive . guardedRhsBody) rhss
        Annotation t _ -> goPositive t
        _ -> pure ()

    goNegative expression = case evaluateWeakHeadNormalForm env expression of
        Variable ident
            | ident == dataName ->
                throwError (NonStrictlyPositive dataName ident)
        Pi _ _ dom codom -> goPositive dom >> goNegative codom
        Application _ f a -> goNegative f >> goNegative a
        Lambda _ _ _ body -> goNegative body
        Let _ _ d b -> goNegative d >> goNegative b
        Case t _mMotive branches ->
            goNegative t >> mapM_ checkNegBranch branches
          where
            checkNegBranch (CaseBranch _ rhss _) =
                mapM_ (goNegative . guardedRhsBody) rhss
        Annotation t _ -> goNegative t
        _ -> pure ()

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
    deriving (Eq)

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
    VoidType -> []
    Abort -> []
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

argumentRelation :: Scope -> Int -> Expression -> Maybe SizeRelation
argumentRelation scope position argument = case stripLocated argument of
    Variable variable
        | Just (origin, relation) <- Map.lookup variable (scopeSizes scope)
        , origin == position ->
            Just relation
    Application Explicit function (Literal (LitInt decrement))
        | Application Explicit (PrimOp IntSub) minuend <- stripLocated function
        , Variable variable <- stripLocated minuend
        , decrement >= 1
        , Just (origin, _) <- Map.lookup variable (scopeSizes scope)
        , origin == position
        , Set.member variable (scopeBounded scope) ->
            Just StrictlySmaller
    other ->
        case [relation | (shape, (origin, relation)) <- scopeShapes scope, origin == position, shape == explicitShape other] of
            relation : _ -> Just relation
            [] -> Nothing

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
    whereCalls = [[] | statement <- wheres, Set.member name (freeVariablesStmt statement)]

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
