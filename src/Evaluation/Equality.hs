{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-11-29
-- modified: 2026-12-26
module Evaluation.Equality
    ( areConvertible
    , areConvertibleWith
    , areDefinitionallyEqual
    ) where

import AST (AccessConstant (..), CaseBranch (..), Clause (..), Expression (..), Guard (..), GuardedRhs (..), Identifier (..), Literal (..), Statement (..), Visibility (..))
import Control.Applicative ((<|>))
import Data.Text (Text)
import qualified Data.Text as Text
import Evaluation.Eval (evaluate, instantiateClosure, vApp)
import Evaluation.Quote (quoteNeutralPair)
import Evaluation.TypeSort (TypeScope, TypeSort (..), declaredTermType, enterBinder, neutralType, nextVariable, outerScopeWith, scopeDepth, typeSort, valueType)
import Evaluation.Value (Closure, Environment, Neutral (..), Value (..), unwrapGlued)
import Substitution (alphaEquivalent)

{- | tell whether two expressions have one value, given the declared types of the names in scope.

the comparison follows the computation rules, eta for functions, and proof irrelevance when both
values have a known type in the proposition sort that agrees. it never contracts a path eliminator
that returns a proof, because such a contraction may never end.
-}
areConvertible :: (Identifier -> Maybe Expression) -> Environment -> Expression -> Expression -> Bool
areConvertible declaredType = areConvertibleWith declaredType declaredType

{- | tell whether two expressions have one value, given separate lookups for
term or constructor types and datatype kinds.
-}
areConvertibleWith ::
    (Identifier -> Maybe Expression) ->
    (Identifier -> Maybe Expression) ->
    Environment ->
    Expression ->
    Expression ->
    Bool
areConvertibleWith termType typeKind env e1 e2 =
    equalVal
        (outerScopeWith (fmap (evaluate env) . termType) (fmap (evaluate env) . typeKind) env)
        (evaluate env e1)
        (evaluate env e2)

-- | the same comparison when no declared type is known, so an eliminator whose result type is a name stays stuck.
areDefinitionallyEqual :: Environment -> Expression -> Expression -> Bool
areDefinitionallyEqual = areConvertible (const Nothing)

-- | compare two values, checking proof irrelevance and contracting path eliminators on equal ends.
equalVal :: TypeScope -> Value -> Value -> Bool
equalVal scope v1 v2
    | equalProofs scope v1 v2 = True
    | Just reduced <- contractPath scope v1 = equalVal scope reduced v2
    | Just reduced <- contractPath scope v2 = equalVal scope v1 reduced
    | otherwise = equalStructure scope v1 v2

{- | compare two types without trying proof irrelevance at the top level, because
a proposition is a type and never a proof of itself even when its constructor
shares its name.
-}
equalTypeVal :: TypeScope -> Value -> Value -> Bool
equalTypeVal scope v1 v2
    | Just reduced <- contractPath scope v1 = equalTypeVal scope reduced v2
    | Just reduced <- contractPath scope v2 = equalTypeVal scope v1 reduced
    | otherwise = case (v1, v2) of
        (VGlued n1 u1, VGlued n2 u2) -> equalNeutral scope n1 n2 || equalTypeVal scope u1 u2
        (VGlued n1 u1, VNeutral n2) -> equalNeutral scope n1 n2 || equalTypeVal scope u1 v2
        (VNeutral n1, VGlued n2 u2) -> equalNeutral scope n1 n2 || equalTypeVal scope v1 u2
        (VGlued _ u1, _) -> equalTypeVal scope u1 v2
        (_, VGlued _ u2) -> equalTypeVal scope v1 u2
        _ -> equalStructure scope v1 v2

{- | compare two values known to inhabit a common type.
when that type is known to be a proposition and neither value contains an
unsolved hole or metavariable, proof irrelevance equates them directly.
-}
equalAtType :: TypeScope -> Value -> Value -> Value -> Bool
equalAtType scope expectedType left right
    | typeSort scope expectedType == Proposition
    , not (valueHasUnsolvedMeta left)
    , not (valueHasUnsolvedMeta right) = True
    | otherwise = equalVal scope left right

-- | tells whether two values are proofs of the same proposition without unsolved holes or metavariables.
equalProofs :: TypeScope -> Value -> Value -> Bool
equalProofs scope v1 v2 = case (valueType scope v1, valueType scope v2) of
    (Just ty1, Just ty2) ->
        typeSort scope ty1 == Proposition
            && typeSort scope ty2 == Proposition
            && equalTypeVal scope ty1 ty2
            && not (valueHasUnsolvedMeta v1)
            && not (valueHasUnsolvedMeta v2)
    _ -> False

{- | contract a path eliminator whose proof is stuck, when its two ends are equal and its result is not a proof.

every proof of an identity between equal ends is the reflexivity proof, so the
eliminator computes to its base case whatever the proof is. a stuck
proof between ends that differ leaves the value alone, so an assumed identity
never moves a value across types. the contraction also sees through the
applications that follow the eliminator.

an eliminator that returns a proof is left alone. nothing is lost, since all
proofs of its proposition are equal, and with an impredicative proposition sort
such a contraction can go on for ever. an eliminator whose result type cannot
be judged is left alone too, which can only make the comparison weaker.
-}
contractPath :: TypeScope -> Value -> Maybe Value
contractPath scope value = case value of
    VNeutral neutral -> contractNeutral neutral
    _ -> Nothing
  where
    contractNeutral neutral = case neutral of
        NJ typeA left motive baseCase right proof
            | typeSort scope (vApp Explicit (vApp Explicit motive right) (VNeutral proof)) == DataType
            , equalAtType scope typeA left right -> Just baseCase
        NApp function visibility argument -> do
            contracted <- contractNeutral function
            Just (vApp visibility contracted argument)
        _ -> Nothing

-- | compare two values that need no path contraction.
equalStructure :: TypeScope -> Value -> Value -> Bool
equalStructure scope v1 v2 = case (v1, v2) of
    (VGlued n1 u1, VGlued n2 u2) ->
        equalNeutral scope n1 n2 || equalVal scope u1 u2
    (VGlued n1 u1, VNeutral n2) ->
        equalNeutral scope n1 n2 || equalVal scope u1 v2
    (VNeutral n1, VGlued n2 u2) ->
        equalNeutral scope n1 n2 || equalVal scope v1 u2
    (VGlued _ u1, _) -> equalVal scope u1 v2
    (_, VGlued _ u2) -> equalVal scope v1 u2
    (VUniverse i, VUniverse j) -> i == j
    (VVoidType, VVoidType) -> True
    (VPrimType t1, VPrimType t2) -> t1 == t2
    (VLit (LitString s), VCon (Identifier "[]") args)
        | null [v | (Explicit, v) <- args] -> Text.null s
    (VCon (Identifier "[]") args, VLit (LitString s))
        | null [v | (Explicit, v) <- args] -> Text.null s
    (VLit (LitString s), VCon (Identifier ":") args) -> equalPackedCons scope s args
    (VCon (Identifier ":") args, VLit (LitString s)) -> equalPackedCons scope s args
    (VLit l1, VLit l2) -> l1 == l2
    (VCon c1 args1, VCon c2 args2) ->
        c1 == c2
            && length args1 == length args2
            && equalConArgs scope (declaredTermType scope c1) args1 args2
    (VPrimOp o1 a1, VPrimOp o2 a2) -> o1 == o2 && equalValList scope a1 a2
    (VId a1 x1 y1, VId a2 x2 y2) ->
        equalTypeVal scope a1 a2 && equalAtType scope a1 x1 x2 && equalAtType scope a1 y1 y2
    (VRefl a1 x1, VRefl a2 x2) ->
        equalVal scope a1 a2 && equalVal scope x1 x2
    (VLambda vis1 _ ty1 clos1, VLambda vis2 _ ty2 clos2) ->
        vis1 == vis2
            && domainsAgree scope ty1 ty2
            && equalClosure scope (ty1 <|> ty2) clos1 clos2
    (VLambda visibility _ domain closure, other) -> equalEta scope visibility domain closure other
    (other, VLambda visibility _ domain closure) -> equalEta scope visibility domain closure other
    (VPi vis1 _ dom1 clos1, VPi vis2 _ dom2 clos2) ->
        vis1 == vis2
            && equalVal scope dom1 dom2
            && equalClosure scope (Just dom1) clos1 clos2
    (VPrimIdentity args1, VPrimIdentity args2) ->
        equalValList scope args1 args2
    (VPrimReflexivity args1, VPrimReflexivity args2) ->
        equalValList scope args1 args2
    (VPrimJ args1, VPrimJ args2) ->
        equalValList scope args1 args2
    (VPrimAbort args1, VPrimAbort args2) ->
        equalValList scope args1 args2
    (VPrimQuotient constant1 args1, VPrimQuotient constant2 args2) ->
        constant1 == constant2 && equalValList scope args1 args2
    (VPrimAccess AccessFixEq args1, VPrimAccess AccessFixEq args2) ->
        length args1 == length args2 && equalValList scope (take 5 args1) (take 5 args2)
    (VPrimAccess constant1 args1, VPrimAccess constant2 args2) ->
        constant1 == constant2 && equalValList scope args1 args2
    (VPrimAccessRun args1, VPrimAccessRun args2) ->
        equalValList scope args1 args2
    (VPrimAccessRec a1 r1 c1 f1 args1, VPrimAccessRec a2 r2 c2 f2 args2) ->
        equalVal scope a1 a2
            && equalVal scope r1 r2
            && equalVal scope c1 c2
            && equalVal scope f1 f2
            && equalValList scope args1 args2
    (VAxiom constant1, VAxiom constant2) -> constant1 == constant2
    (VNeutral n1, VNeutral n2) -> equalNeutral scope n1 n2
    _ -> False

{- | compare a lambda with a value that is not one, by eta conversion.

a function is equal to the lambda that applies it to its argument, so the body of the
lambda is compared with the other value applied to a fresh variable. the comparison
goes under the binder of the lambda and so ends, whatever the other value is, and a
stuck term, a constructor that still waits for arguments and a definition all
count as functions here, since the terms compared are well typed.
-}
equalEta :: TypeScope -> Visibility -> Maybe Value -> Closure -> Value -> Bool
equalEta scope visibility domain closure other =
    let argument = nextVariable scope
     in equalVal (enterBinder domain scope) (instantiateClosure closure argument) (vApp visibility other argument)

{- | compare the written domains of two lambdas.

a lambda whose domain was never written, such as the solution of a metavariable
by pattern unification, takes the domain of the other side, since two functions
that are compared have the same type. two written domains must agree.
-}
domainsAgree :: TypeScope -> Maybe Value -> Maybe Value -> Bool
domainsAgree scope (Just left) (Just right) = equalVal scope left right
domainsAgree _ _ _ = True

-- | compare two bodies below one binder with the given domain.
equalClosure :: TypeScope -> Maybe Value -> Closure -> Closure -> Bool
equalClosure scope domain clos1 clos2 =
    let argument = nextVariable scope
     in equalVal (enterBinder domain scope) (instantiateClosure clos1 argument) (instantiateClosure clos2 argument)

equalNeutral :: TypeScope -> Neutral -> Neutral -> Bool
equalNeutral _ (NVar x) (NVar y) = x == y
equalNeutral _ (NLevel l1) (NLevel l2) = l1 == l2
equalNeutral _ (NMetaVar i) (NMetaVar j) = i == j
equalNeutral _ (NHole x) (NHole y) = x == y
equalNeutral scope (NApp f1 vis1 a1) (NApp f2 vis2 a2) =
    vis1 == vis2
        && equalNeutral scope f1 f2
        && case neutralType scope f1 of
            Just fnType -> case unwrapGlued fnType of
                VPi expectedVis _ domain _ | expectedVis == vis1 -> equalAtType scope domain a1 a2
                _ -> equalVal scope a1 a2
            Nothing -> equalVal scope a1 a2
equalNeutral scope (NJ a1 x1 p1 d1 y1 _) (NJ a2 x2 p2 d2 y2 _) =
    and [ equalVal scope a1 a2
        , equalVal scope x1 x2
        , equalVal scope p1 p2
        , equalVal scope d1 d2
        , equalVal scope y1 y2
        ]
equalNeutral scope (NQuotLift a1 r1 b1 f1 _ q1) (NQuotLift a2 r2 b2 f2 _ q2) =
    and [ equalVal scope a1 a2
        , equalVal scope r1 r2
        , equalVal scope b1 b2
        , equalVal scope f1 f2
        , equalNeutral scope q1 q2
        ]
equalNeutral scope (NAccessFix a1 r1 c1 f1 x1 _) (NAccessFix a2 r2 c2 f2 x2 _) =
    equalValList scope [a1, r1, c1, f1, x1] [a2, r2, c2, f2, x2]
equalNeutral scope (NAbort t1 v1) (NAbort t2 v2) =
    equalVal scope t1 t2 && equalNeutral scope v1 v2
equalNeutral scope (NStuck x) (NStuck y) = equalVal scope x y
equalNeutral scope (NStuck x) y = equalVal scope x (VNeutral y)
equalNeutral scope x (NStuck y) = equalVal scope (VNeutral x) y
equalNeutral scope (NPrimOp o1 as1) (NPrimOp o2 as2) =
    o1 == o2 && equalValList scope as1 as2
equalNeutral scope (NByRun v1) (NByRun v2) =
    equalVal scope v1 v2
equalNeutral scope (NCase t1 _ branches1 env1) (NCase t2 _ branches2 env2) =
    equalVal scope (VNeutral t1) (VNeutral t2)
        && equalWritten scope (NCase (NHole Nothing) Nothing branches1 env1) (NCase (NHole Nothing) Nothing branches2 env2)
equalNeutral scope local1@NLocal{} local2@NLocal{} = equalWritten scope local1 local2
equalNeutral _ _ _ = False

{- | compare two stuck terms that hold unevaluated branches or definitions, by writing both out.
the values that they captured are put in for their names, so terms with other captured values differ.
-}
equalWritten :: TypeScope -> Neutral -> Neutral -> Bool
equalWritten scope left right = uncurry alphaEquivalent (quoteNeutralPair (scopeDepth scope) left right)

equalPackedCons :: TypeScope -> Text -> [(Visibility, Value)] -> Bool
equalPackedCons scope s args =
    case (Text.uncons s, [v | (Explicit, v) <- args]) of
        (Just (c, rest), [headVal, tailVal]) ->
            equalVal scope (VLit (LitChar c)) headVal
                && equalVal scope (VLit (LitString rest)) tailVal
        _ -> False

equalValList :: TypeScope -> [Value] -> [Value] -> Bool
equalValList _ [] [] = True
equalValList scope (a : as) (b : bs) =
    equalVal scope a b && equalValList scope as bs
equalValList _ _ _ = False

{- | compare constructor arguments left to right, using the constructor's declared
parameter types so proof fields are equated by proof irrelevance.
-}
equalConArgs :: TypeScope -> Maybe Value -> [(Visibility, Value)] -> [(Visibility, Value)] -> Bool
equalConArgs _ _ [] [] = True
equalConArgs scope mType ((vis1, a1) : rest1) ((vis2, a2) : rest2)
    | vis1 /= vis2 = False
    | otherwise = case mType of
        Just fnType -> case unwrapGlued fnType of
            VPi expectedVis _ domain codomain
                | expectedVis == vis1 ->
                    equalAtType scope domain a1 a2
                        && equalConArgs scope (Just (instantiateClosure codomain a1)) rest1 rest2
            _ -> equalVal scope a1 a2 && equalConArgs scope Nothing rest1 rest2
        Nothing -> equalVal scope a1 a2 && equalConArgs scope Nothing rest1 rest2
equalConArgs _ _ _ _ = False

{- | tells whether a semantic value contains an unsolved hole or metavariable
without unfolding glued definitions or entering closures.
-}
valueHasUnsolvedMeta :: Value -> Bool
valueHasUnsolvedMeta value = case value of
    VHole _ -> True
    VMetaVar _ -> True
    VNeutral neutral -> neutralHasUnsolvedMeta neutral
    VGlued neutral _ -> neutralHasUnsolvedMeta neutral
    VCon _ args -> any (valueHasUnsolvedMeta . snd) args
    VId a x y -> any valueHasUnsolvedMeta [a, x, y]
    VRefl a x -> valueHasUnsolvedMeta a || valueHasUnsolvedMeta x
    VPrimOp _ args -> any valueHasUnsolvedMeta args
    VPrimIdentity args -> any valueHasUnsolvedMeta args
    VPrimReflexivity args -> any valueHasUnsolvedMeta args
    VPrimJ args -> any valueHasUnsolvedMeta args
    VPrimAbort args -> any valueHasUnsolvedMeta args
    VPrimQuotient _ args -> any valueHasUnsolvedMeta args
    VPrimAccess _ args -> any valueHasUnsolvedMeta args
    VPrimAccessRun args -> any valueHasUnsolvedMeta args
    VPrimAccessRec a r c f args -> any valueHasUnsolvedMeta (a : r : c : f : args)
    _ -> False

-- | tells whether a neutral term contains an unsolved hole or metavariable.
neutralHasUnsolvedMeta :: Neutral -> Bool
neutralHasUnsolvedMeta neutral = case neutral of
    NMetaVar _ -> True
    NHole _ -> True
    NApp fn _ arg -> neutralHasUnsolvedMeta fn || valueHasUnsolvedMeta arg
    NCase scrutinee mResult branches _ ->
        neutralHasUnsolvedMeta scrutinee
            || maybe False valueHasUnsolvedMeta mResult
            || any branchHasUnsolvedMeta branches
    NJ a x p d y prf -> any valueHasUnsolvedMeta [a, x, p, d, y] || neutralHasUnsolvedMeta prf
    NQuotLift a r b f h q -> any valueHasUnsolvedMeta [a, r, b, f, h] || neutralHasUnsolvedMeta q
    NAccessFix a r c f x h -> any valueHasUnsolvedMeta [a, r, c, f, x, h]
    NAbort ty prf -> valueHasUnsolvedMeta ty || neutralHasUnsolvedMeta prf
    NStuck inner -> valueHasUnsolvedMeta inner
    NPrimOp _ args -> any valueHasUnsolvedMeta args
    NByRun inner -> valueHasUnsolvedMeta inner
    NLocal _ statements _ -> any statementHasUnsolvedMeta statements
    _ -> False

-- | tells whether a guarded right-hand side mentions an unsolved hole or metavariable.
rhsHasUnsolvedMeta :: GuardedRhs -> Bool
rhsHasUnsolvedMeta (GuardedRhs guards body) = any guardHasUnsolvedMeta guards || exprHasUnsolvedMeta body
  where
    guardHasUnsolvedMeta (BoolGuard cond) = exprHasUnsolvedMeta cond
    guardHasUnsolvedMeta (PatGuard _ scrut) = exprHasUnsolvedMeta scrut

{- | tells whether guarded results and local definitions mention an unsolved
hole or metavariable.
-}
guardedResultHasUnsolvedMeta :: [GuardedRhs] -> [Statement] -> Bool
guardedResultHasUnsolvedMeta rhss wheres = any rhsHasUnsolvedMeta rhss || any statementHasUnsolvedMeta wheres

-- | tells whether a function clause mentions an unsolved hole or metavariable.
clauseHasUnsolvedMeta :: Clause -> Bool
clauseHasUnsolvedMeta (Clause _ _ rhss wheres) = guardedResultHasUnsolvedMeta rhss wheres

-- | tells whether a case branch mentions an unsolved hole or metavariable.
branchHasUnsolvedMeta :: CaseBranch -> Bool
branchHasUnsolvedMeta (CaseBranch _ rhss wheres) = guardedResultHasUnsolvedMeta rhss wheres

-- | tells whether a local statement mentions an unsolved hole or metavariable.
statementHasUnsolvedMeta :: Statement -> Bool
statementHasUnsolvedMeta stmt = case stmt of
    TypeSignature _ ty -> exprHasUnsolvedMeta ty
    Definition _ _ mTy body -> maybe False exprHasUnsolvedMeta mTy || exprHasUnsolvedMeta body
    FunctionClause clause -> clauseHasUnsolvedMeta clause
    FunctionDefinition _ _ mTy clauses ->
        maybe False exprHasUnsolvedMeta mTy || any clauseHasUnsolvedMeta clauses
    Evaluation expr -> exprHasUnsolvedMeta expr
    _ -> False

-- | tells whether a surface expression mentions an unsolved hole or metavariable.
exprHasUnsolvedMeta :: Expression -> Bool
exprHasUnsolvedMeta expr = case expr of
    Hole _ -> True
    MetaVar _ -> True
    Located _ inner -> exprHasUnsolvedMeta inner
    Annotation term ty -> exprHasUnsolvedMeta term || exprHasUnsolvedMeta ty
    Application _ fn arg -> exprHasUnsolvedMeta fn || exprHasUnsolvedMeta arg
    Lambda _ _ mTy body -> maybe False exprHasUnsolvedMeta mTy || exprHasUnsolvedMeta body
    Pi _ _ dom cod -> exprHasUnsolvedMeta dom || exprHasUnsolvedMeta cod
    Let _ mTy defExpr body -> maybe False exprHasUnsolvedMeta mTy || exprHasUnsolvedMeta defExpr || exprHasUnsolvedMeta body
    Case scrutinee mMotive branches ->
        exprHasUnsolvedMeta scrutinee
            || maybe False (exprHasUnsolvedMeta . snd) mMotive
            || any branchHasUnsolvedMeta branches
    Projection target _ -> exprHasUnsolvedMeta target
    RecordLiteral _ fields -> any (exprHasUnsolvedMeta . snd) fields
    Tuple elems -> any exprHasUnsolvedMeta elems
    ByRun inner -> exprHasUnsolvedMeta inner
    _ -> False
