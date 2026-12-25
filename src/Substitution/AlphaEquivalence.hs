-- author: Walter Linhares
-- created: 2026-11-29
-- modified: 2026-12-25

{- | equality of expressions up to the names of their binders.

the two sides are read together, and each binder is known by the depth at which it was met. a bound
variable is compared by the depth of its binder and a free one by its name. no binder is renamed and
no name is made, so a name that is chosen for one pair of binders can never be that of another, which
is how two different fields of one pattern were once taken for the same variable.
-}
module Substitution.AlphaEquivalence (
    alphaEquivalent,
) where

import AST (CaseBranch (..), Clause (..), Expression (..), Guard (..), GuardedRhs (..), Identifier, Pattern (..), Statement (..))
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import LiteralSemantics (literalPatternsEquivalent)
import Substitution.FreeVariables (patternBindings, statementBindings)

-- | the binders around the two sides, each with the depth at which it was met.
data Scope = Scope
    { scopeDepth :: !Int
    , scopeLeft :: !(Map Identifier Int)
    , scopeRight :: !(Map Identifier Int)
    }

-- | the scope inside one more pair of binders, which hide earlier ones of the same name.
bindPair :: Scope -> (Identifier, Identifier) -> Scope
bindPair scope (leftName, rightName) =
    Scope
        { scopeDepth = depth + 1
        , scopeLeft = Map.insert leftName depth (scopeLeft scope)
        , scopeRight = Map.insert rightName depth (scopeRight scope)
        }
  where
    depth = scopeDepth scope

-- | the scope inside two lists of binders that correspond in order, or nothing when one side has more.
bindAll :: Scope -> [Identifier] -> [Identifier] -> Maybe Scope
bindAll scope left right
    | length left == length right = Just (foldl bindPair scope (zip left right))
    | otherwise = Nothing

{- | checks expression equality modulo lexical binder renaming.
free variables and non-binder syntax retain their original identities.
-}
alphaEquivalent :: Expression -> Expression -> Bool
alphaEquivalent = sameExpression (Scope 0 Map.empty Map.empty)

-- | two variables are the same when one pair of binders binds both, or when both are free and have one name.
sameVariable :: Scope -> Identifier -> Identifier -> Bool
sameVariable scope left right = case (Map.lookup left (scopeLeft scope), Map.lookup right (scopeRight scope)) of
    (Nothing, Nothing) -> left == right
    (leftDepth, rightDepth) -> leftDepth == rightDepth

-- | compares two expressions below the binders of a scope. source locations are not part of an expression.
sameExpression :: Scope -> Expression -> Expression -> Bool
sameExpression scope leftExpression rightExpression =
    case (leftExpression, rightExpression) of
        (Located _ left, right) -> same left right
        (left, Located _ right) -> same left right
        (Variable left, Variable right) -> sameVariable scope left right
        (Universe left, Universe right) -> left == right
        (Identity, Identity) -> True
        (Reflexivity, Reflexivity) -> True
        (J, J) -> True
        (Quotient left, Quotient right) -> left == right
        (Axiom left, Axiom right) -> left == right
        (VoidType, VoidType) -> True
        (Abort, Abort) -> True
        (ByRun left, ByRun right) -> same left right
        (Hole _, Hole _) -> True
        (MetaVar left, MetaVar right) -> left == right
        (Literal left, Literal right) -> literalPatternsEquivalent left right
        (PrimType left, PrimType right) -> left == right
        (PrimOp left, PrimOp right) -> left == right
        (Projection left leftField, Projection right rightField) -> leftField == rightField && same left right
        (RecordLiteral left leftFields, RecordLiteral right rightFields) ->
            sameVariable scope left right && sameList (\(leftField, leftValue) (rightField, rightValue) -> leftField == rightField && same leftValue rightValue) leftFields rightFields
        (Case left leftMotive leftBranches, Case right rightMotive rightBranches) ->
            same left right && sameOptional sameMotive leftMotive rightMotive && sameList (sameBranch scope) leftBranches rightBranches
        (Let leftName leftType leftValue leftBody, Let rightName rightType rightValue rightBody) ->
            sameOptional same leftType rightType && same leftValue rightValue && sameUnder (leftName, leftBody) (rightName, rightBody)
        (Application leftVisibility leftFunction leftArgument, Application rightVisibility rightFunction rightArgument) ->
            leftVisibility == rightVisibility && same leftFunction rightFunction && same leftArgument rightArgument
        (Annotation left leftType, Annotation right rightType) -> same left right && same leftType rightType
        (Tuple left, Tuple right) -> sameList same left right
        (Lambda leftVisibility leftName leftType leftBody, Lambda rightVisibility rightName rightType rightBody) ->
            leftVisibility == rightVisibility && sameOptional same leftType rightType && sameUnder (leftName, leftBody) (rightName, rightBody)
        (Pi leftVisibility leftName leftDomain leftCodomain, Pi rightVisibility rightName rightDomain rightCodomain) ->
            leftVisibility == rightVisibility && same leftDomain rightDomain && sameUnder (leftName, leftCodomain) (rightName, rightCodomain)
        _ -> False
  where
    same = sameExpression scope
    sameMotive = sameUnder
    sameUnder (leftName, leftBody) (rightName, rightBody) = sameExpression (bindPair scope (leftName, rightName)) leftBody rightBody

-- | compares the branches of two matches, whose patterns bind their variables in order.
sameBranch :: Scope -> CaseBranch -> CaseBranch -> Bool
sameBranch scope (CaseBranch left leftBodies leftLocals) (CaseBranch right rightBodies rightLocals) =
    samePattern left right && sameScoped scope (patternBindings left) (patternBindings right) (leftBodies, leftLocals) (rightBodies, rightLocals)

{- | compares guarded bodies with their local definitions, below the variables of a pattern. the local
definitions see each other, whatever their order of use is, and correspond in the written order.
-}
sameScoped :: Scope -> [Identifier] -> [Identifier] -> ([GuardedRhs], [Statement]) -> ([GuardedRhs], [Statement]) -> Bool
sameScoped scope left right (leftBodies, leftLocals) (rightBodies, rightLocals) =
    case bindAll scope left right >>= \inner -> bindAll inner (concatMap statementBindings leftLocals) (concatMap statementBindings rightLocals) of
        Nothing -> False
        Just inner -> sameList (sameGuarded inner) leftBodies rightBodies && sameList (sameStatement inner) leftLocals rightLocals

-- | compares two guarded bodies. a pattern guard binds its variables for the guards after it and for the body.
sameGuarded :: Scope -> GuardedRhs -> GuardedRhs -> Bool
sameGuarded scope (GuardedRhs leftGuards leftBody) (GuardedRhs rightGuards rightBody) = case (leftGuards, rightGuards) of
    ([], []) -> sameExpression scope leftBody rightBody
    (BoolGuard left : leftRest, BoolGuard right : rightRest) ->
        sameExpression scope left right && sameGuarded scope (GuardedRhs leftRest leftBody) (GuardedRhs rightRest rightBody)
    (PatGuard leftPattern left : leftRest, PatGuard rightPattern right : rightRest) ->
        samePattern leftPattern rightPattern
            && sameExpression scope left right
            && any (\inner -> sameGuarded inner (GuardedRhs leftRest leftBody) (GuardedRhs rightRest rightBody)) (bindAll scope (patternBindings leftPattern) (patternBindings rightPattern))
    _ -> False

-- | compares two local statements, whose own names are already in the scope.
sameStatement :: Scope -> Statement -> Statement -> Bool
sameStatement scope leftStatement rightStatement = case (leftStatement, rightStatement) of
    (TypeSignature left leftType, TypeSignature right rightType) -> sameVariable scope left right && sameExpression scope leftType rightType
    (Definition leftPartial left leftType leftBody, Definition rightPartial right rightType rightBody) ->
        leftPartial == rightPartial && sameVariable scope left right && sameOptional (sameExpression scope) leftType rightType && sameExpression scope leftBody rightBody
    (FunctionDefinition leftPartial left leftType leftClauses, FunctionDefinition rightPartial right rightType rightClauses) ->
        leftPartial == rightPartial && sameVariable scope left right && sameOptional (sameExpression scope) leftType rightType && sameList (sameClause scope) leftClauses rightClauses
    (FunctionClause left, FunctionClause right) -> sameClause scope left right
    (Evaluation left, Evaluation right) -> sameExpression scope left right
    _ -> leftStatement == rightStatement

-- | compares two clauses, whose patterns bind their variables from left to right.
sameClause :: Scope -> Clause -> Clause -> Bool
sameClause scope (Clause left leftPatterns leftBodies leftLocals) (Clause right rightPatterns rightBodies rightLocals) =
    sameVariable scope left right
        && sameList samePattern leftPatterns rightPatterns
        && sameScoped scope (concatMap patternBindings leftPatterns) (concatMap patternBindings rightPatterns) (leftBodies, leftLocals) (rightBodies, rightLocals)

{- | compares the structure of two patterns and ignores the names that they bind.
constructors and literals must match exactly.
-}
samePattern :: Pattern -> Pattern -> Bool
samePattern leftPattern rightPattern = case (leftPattern, rightPattern) of
    (PatVar _, PatVar _) -> True
    (PatHidden _, PatHidden _) -> True
    (PatWild, PatWild) -> True
    (PatAs _ left, PatAs _ right) -> samePattern left right
    (PatLit left, PatLit right) -> literalPatternsEquivalent left right
    (PatCon left leftFields, PatCon right rightFields) -> left == right && sameList samePattern leftFields rightFields
    (PatTuple left, PatTuple right) -> sameList samePattern left right
    (PatList left, PatList right) -> sameList samePattern left right
    _ -> False

-- | compares two lists item by item, and lists of different lengths are never the same.
sameList :: (a -> b -> Bool) -> [a] -> [b] -> Bool
sameList sameItem left right = length left == length right && and (zipWith sameItem left right)

-- | compares two optional values, which are the same when both are missing.
sameOptional :: (a -> b -> Bool) -> Maybe a -> Maybe b -> Bool
sameOptional sameValue left right = case (left, right) of
    (Nothing, Nothing) -> True
    (Just leftValue, Just rightValue) -> sameValue leftValue rightValue
    _ -> False
