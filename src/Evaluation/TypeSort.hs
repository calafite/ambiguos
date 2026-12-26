-- author: Walter Linhares
-- created: 2026-12-24
-- modified: 2026-12-26

{- | whether a type, given as a value, is a proposition.

conversion compares values, which carry no types, but it must know when a stuck eliminator returns a
proof: such an eliminator is never contracted, because all proofs of a proposition are equal and the
contraction of a proof may never end. the answer is read from the declared types of the names in the
value and from the types of the variables that the comparison has bound. it is never guessed.
-}
module Evaluation.TypeSort (
    DeclaredTypes,
    TypeScope,
    TypeSort (..),
    outerScope,
    enterBinder,
    nextVariable,
    scopeDepth,
    typeSort,
    valueType,
) where

import AST (CaseBranch (..), GuardedRhs (..), Identifier, QuotientConstant (..), UniverseLevel (..), Visibility (..))
import Data.Maybe (listToMaybe)
import Evaluation.Eval (evaluate, insertWheres, instantiateClosure, vApp)
import Evaluation.LocalBlock (typeInBlock)
import Evaluation.Value (Environment, Neutral (..), Value (..), insertVar, unwrapGlued)
import Substitution (patternBindings)

-- | the declared type of a name, as a value, when it has one.
type DeclaredTypes = Identifier -> Maybe Value

-- | the types in scope: those of the names, and those of the variables that a comparison has bound, innermost first.
data TypeScope = TypeScope
    { scopeDeclared :: DeclaredTypes
    , scopeDepth :: !Int
    , scopeBound :: ![Maybe Value]
    }

-- | what is known of the sort of a type.
data TypeSort
    = Proposition
    | DataType
    | UnknownSort
    deriving (Eq, Show)

-- | the scope outside every binder.
outerScope :: DeclaredTypes -> TypeScope
outerScope declared = TypeScope declared 0 []

-- | the scope below one more binder, whose domain may not be written.
enterBinder :: Maybe Value -> TypeScope -> TypeScope
enterBinder domain scope = scope{scopeDepth = scopeDepth scope + 1, scopeBound = domain : scopeBound scope}

-- | the variable that the next binder to be entered stands for.
nextVariable :: TypeScope -> Value
nextVariable = VNeutral . NLevel . scopeDepth

{- | the sort a type lives in.
a product lives where its codomain does, an identity is a proposition, and a quotient lives where its
carrier does. a name for a type is judged by its declared kind before it is unfolded, and a match
that does not compute by the first branch that says something, since its branches have one sort.
-}
typeSort :: TypeScope -> Value -> TypeSort
typeSort scope value = case value of
    VPi _ _ domain codomain -> typeSort (enterBinder (Just domain) scope) (instantiateClosure codomain (nextVariable scope))
    VId{} -> Proposition
    VUniverse _ -> DataType
    VVoidType -> DataType
    VPrimType _ -> DataType
    VPrimQuotient QuotientType [carrier, _] -> typeSort scope carrier
    VNeutral neutral -> neutralSort scope neutral
    VGlued neutral unfolded -> case neutralSort scope neutral of
        UnknownSort -> typeSort scope unfolded
        known -> known
    _ -> UnknownSort

-- | the sort of a type that does not compute, read from its kind.
neutralSort :: TypeScope -> Neutral -> TypeSort
neutralSort scope neutral = case neutral of
    NCase _ branches environment -> firstKnown [typeSort scope body | branch <- branches, body <- branchBodies environment branch]
    NApp (NStuck (VPrimType _)) _ _ -> DataType
    _ -> maybe UnknownSort kindSort (neutralType scope neutral)
  where
    firstKnown sorts = maybe UnknownSort id (listToMaybe (filter (/= UnknownSort) sorts))
    kindSort kind = case unwrapGlued kind of
        VUniverse PropLevel -> Proposition
        VUniverse (UFixed _) -> DataType
        _ -> UnknownSort

-- | the results of a branch, with the names of its pattern left as variables.
branchBodies :: Environment -> CaseBranch -> [Value]
branchBodies environment (CaseBranch pattern results wheres) = [evaluate inner body | GuardedRhs _ body <- results]
  where
    inner = insertWheres (foldr opaque environment (patternBindings pattern)) wheres
    opaque name = insertVar name (VNeutral (NVar name))

-- | the type of a term that does not compute, when it can be read from its head.
neutralType :: TypeScope -> Neutral -> Maybe Value
neutralType scope neutral = case neutral of
    NVar name -> scopeDeclared scope name
    NLevel level
        | level >= 0 && level < scopeDepth scope ->
            case drop (scopeDepth scope - 1 - level) (scopeBound scope) of
                domain : _ -> domain
                _ -> Nothing
        | otherwise -> Nothing
    NApp function vis argument -> do
        functionType <- neutralType scope function
        case unwrapGlued functionType of
            VPi expectedVis _ _ codomain | expectedVis == vis -> Just (instantiateClosure codomain argument)
            _ -> Nothing
    NJ _ _ motive _ right proof -> Just (vApp Explicit (vApp Explicit motive right) (VNeutral proof))
    NQuotLift _ _ target _ _ _ -> Just target
    NAccessFix _ _ motive _ point _ -> Just (vApp Explicit motive point)
    NAbort target _ -> Just target
    NLocal name statements environment -> evaluate (insertWheres environment statements) <$> typeInBlock name statements
    NStuck value -> valueType scope value
    _ -> Nothing

-- | the type of a semantic value, when it can be read from its head, constructor, or reflexivity.
valueType :: TypeScope -> Value -> Maybe Value
valueType scope value = case value of
    VNeutral neutral -> neutralType scope neutral
    VGlued neutral _ -> neutralType scope neutral
    VCon constructor args -> applyTypeArgs (scopeDeclared scope constructor) args
    VRefl domain endpoint -> Just (VId domain endpoint endpoint)
    _ -> Nothing

-- | instantiates a function type with the arguments applied to a constructor.
applyTypeArgs :: Maybe Value -> [(Visibility, Value)] -> Maybe Value
applyTypeArgs mType [] = mType
applyTypeArgs (Just fnType) ((vis, arg) : rest) = case unwrapGlued fnType of
    VPi expectedVis _ _ codomain | expectedVis == vis ->
        applyTypeArgs (Just (instantiateClosure codomain arg)) rest
    _ -> Nothing
applyTypeArgs Nothing _ = Nothing
