{-# LANGUAGE OverloadedStrings #-}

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
    outerScopeWith,
    enterBinder,
    nextVariable,
    scopeDepth,
    declaredTermType,
    typeSort,
    neutralType,
    valueType,
) where

import AST (AccessConstant (..), AxiomConstant (..), CaseBranch (..), Expression (..), GuardedRhs (..), Identifier (..), QuotientConstant (..), UniverseLevel (..), Visibility (..))
import Data.Maybe (listToMaybe)
import Evaluation.Eval (evaluate, insertWheres, instantiateClosure, vApp)
import Evaluation.LocalBlock (typeInBlock)
import Evaluation.Value (Closure (..), Environment, Neutral (..), Value (..), emptyEnvironment, environmentFromList, insertVar, unwrapGlued)
import Substitution (patternBindings)

-- | the declared type of a name, as a value, when it has one.
type DeclaredTypes = Identifier -> Maybe Value

{- | the types in scope: term and constructor types, datatype kinds, and the
types of the variables that a comparison has bound, innermost first.
-}
data TypeScope = TypeScope
    { scopeTermTypes :: DeclaredTypes
    , scopeTypeKinds :: DeclaredTypes
    , scopeBool :: Value
    , scopeTrue :: Value
    , scopeDepth :: !Int
    , scopeBound :: ![Maybe Value]
    }

-- | what is known of the sort of a type.
data TypeSort
    = Proposition
    | DataType
    | UnknownSort
    deriving (Eq, Show)

-- | the scope outside every binder when one lookup serves both terms and types.
outerScope :: DeclaredTypes -> TypeScope
outerScope declared = outerScopeWith declared declared emptyEnvironment

{- | the scope outside every binder with separate lookups for unambiguous term
or constructor types and datatype kinds. a name that is both a datatype and a
constructor has no certain term reading, so term lookups answer nothing for it
while kind lookups still report its datatype sort.
-}
outerScopeWith :: DeclaredTypes -> DeclaredTypes -> Environment -> TypeScope
outerScopeWith termTypes typeKinds env =
    TypeScope
        termTypes
        typeKinds
        (evaluate env (Variable (Identifier "Bool")))
        (evaluate env (Variable (Identifier "True")))
        0
        []

-- | the declared type of a term or constructor in scope, answering nothing for names that are also datatypes.
declaredTermType :: TypeScope -> Identifier -> Maybe Value
declaredTermType scope name = do
    termTy <- scopeTermTypes scope name
    case scopeTypeKinds scope name of
        Just kind | endsInUniverse scope kind && not (endsInUniverse scope termTy) -> Nothing
        _ -> Just termTy

-- | tells whether a semantic type ends directly in a universe after its product binders.
endsInUniverse :: TypeScope -> Value -> Bool
endsInUniverse scope value = case value of
    VUniverse _ -> True
    VPi _ _ domain codomain ->
        endsInUniverse (enterBinder (Just domain) scope) (instantiateClosure codomain (nextVariable scope))
    _ -> False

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
    NCase _ _ branches environment -> firstKnown [typeSort scope body | branch <- branches, body <- branchBodies environment branch]
    NApp (NStuck (VPrimType _)) _ _ -> DataType
    _ -> maybe UnknownSort kindSort (neutralKind scope neutral)
  where
    firstKnown sorts = maybe UnknownSort id (listToMaybe (filter (/= UnknownSort) sorts))
    kindSort kind = case unwrapGlued kind of
        VUniverse PropLevel -> Proposition
        VUniverse (UFixed _) -> DataType
        _ -> UnknownSort

-- | the kind of a type-level neutral term, reading datatype names from the kind lookup.
neutralKind :: TypeScope -> Neutral -> Maybe Value
neutralKind scope neutral = case neutral of
    NVar name -> scopeTypeKinds scope name
    NLevel level
        | level >= 0 && level < scopeDepth scope ->
            case drop (scopeDepth scope - 1 - level) (scopeBound scope) of
                domain : _ -> domain
                _ -> Nothing
        | otherwise -> Nothing
    NApp function vis argument -> do
        functionKind <- neutralKind scope function
        case unwrapGlued functionKind of
            VPi expectedVis _ _ codomain | expectedVis == vis -> Just (instantiateClosure codomain argument)
            _ -> Nothing
    other -> neutralType scope other

-- | the results of a branch, with the names of its pattern left as variables.
branchBodies :: Environment -> CaseBranch -> [Value]
branchBodies environment (CaseBranch pattern results wheres) = [evaluate inner body | GuardedRhs _ body <- results]
  where
    inner = insertWheres (foldr opaque environment (patternBindings pattern)) wheres
    opaque name = insertVar name (VNeutral (NVar name))

-- | the type of a term that does not compute, when it can be read with certainty from its head or written motive.
neutralType :: TypeScope -> Neutral -> Maybe Value
neutralType scope neutral = case neutral of
    NVar name -> declaredTermType scope name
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
    NByRun boolVal -> Just (VId (scopeBool scope) boolVal (scopeTrue scope))
    NCase _ resultType _ _ -> resultType
    NLocal name statements environment -> evaluate (insertWheres environment statements) <$> typeInBlock name statements
    NStuck value -> valueType scope value
    _ -> Nothing

-- | the type of a semantic value, when it can be read with certainty from its head, constructor, or axiom form.
valueType :: TypeScope -> Value -> Maybe Value
valueType scope value = case value of
    VNeutral neutral -> neutralType scope neutral
    VGlued neutral _ -> neutralType scope neutral
    VCon constructor args -> applyTypeArgs (declaredTermType scope constructor) args
    VRefl domain endpoint -> Just (VId domain endpoint endpoint)
    VAxiom AxiomPropext -> Just propextValueType
    VPrimQuotient QuotientMake [carrier, relation, _] -> Just (VPrimQuotient QuotientType [carrier, relation])
    VPrimQuotient QuotientSound [carrier, relation, left, right, _] ->
        Just
            ( VId
                (VPrimQuotient QuotientType [carrier, relation])
                (VPrimQuotient QuotientMake [carrier, relation, left])
                (VPrimQuotient QuotientMake [carrier, relation, right])
            )
    VPrimQuotient QuotientInduction [_, _, motive, _, quotient] -> Just (vApp Explicit motive quotient)
    VPrimAccess AccessFixEq [carrier, relation, motive, functional, point, proof, step] ->
        Just
            ( VId
                (vApp Explicit motive point)
                (VNeutral (NAccessFix carrier relation motive functional point proof))
                (vApp Explicit (vApp Explicit functional point) (accessRecLambda carrier relation motive functional point step))
            )
    _ -> Nothing

-- | the semantic type of propositional extensionality.
propextValueType :: Value
propextValueType =
    evaluate emptyEnvironment $
        Pi Implicit pName (Universe PropLevel)
            $ Pi Implicit qName (Universe PropLevel)
            $ Pi Explicit wildName (Pi Explicit wildName (Variable pName) (Variable qName))
            $ Pi Explicit wildName (Pi Explicit wildName (Variable qName) (Variable pName))
            $ Application Explicit (Application Explicit (Application Explicit Identity (Universe PropLevel)) (Variable pName)) (Variable qName)
  where
    pName = Identifier "p#"
    qName = Identifier "q#"
    wildName = Identifier "_#"

{- | the recursive callback that the unfolding equation of accessibility recursion
passes to its functional.
-}
accessRecLambda :: Value -> Value -> Value -> Value -> Value -> Value -> Value
accessRecLambda carrier relation motive functional point step =
    VLambda Explicit yName (Just carrier) (Closure yName innerBody callbackEnv)
  where
    aName = Identifier "a#"
    rName = Identifier "r#"
    cName = Identifier "c#"
    fName = Identifier "f#"
    xName = Identifier "x#"
    kName = Identifier "k#"
    yName = Identifier "y"
    ryName = Identifier "ry"
    callbackEnv =
        environmentFromList
            [ (aName, carrier)
            , (rName, relation)
            , (cName, motive)
            , (fName, functional)
            , (xName, point)
            , (kName, step)
            ]
    apply = Application Explicit
    ryDomain = apply (apply (Variable rName) (Variable yName)) (Variable xName)
    callRec =
        foldl
            apply
            (Access AccessFix)
            [ Variable aName
            , Variable rName
            , Variable cName
            , Variable fName
            , Variable yName
            , apply (apply (Variable kName) (Variable yName)) (Variable ryName)
            ]
    innerBody = Lambda Explicit ryName (Just ryDomain) callRec

-- | instantiates a function type with the arguments applied to a constructor.
applyTypeArgs :: Maybe Value -> [(Visibility, Value)] -> Maybe Value
applyTypeArgs mType [] = mType
applyTypeArgs (Just fnType) ((vis, arg) : rest) = case unwrapGlued fnType of
    VPi expectedVis _ _ codomain | expectedVis == vis ->
        applyTypeArgs (Just (instantiateClosure codomain arg)) rest
    _ -> Nothing
applyTypeArgs Nothing _ = Nothing
