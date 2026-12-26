{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-11-29
-- modified: 2026-12-26
module Evaluation.Equality
    ( areConvertible
    , areDefinitionallyEqual
    ) where

import AST (AccessConstant (..), Expression, Identifier (..), Literal (..), Visibility (..))
import Control.Applicative ((<|>))
import Data.Text (Text)
import qualified Data.Text as Text
import Evaluation.Eval (evaluate, instantiateClosure, vApp)
import Evaluation.Quote (quoteNeutralPair)
import Evaluation.TypeSort (TypeScope, TypeSort (..), enterBinder, nextVariable, outerScope, scopeDepth, typeSort, valueType)
import Evaluation.Value (Closure, Environment, Neutral (..), Value (..))
import Substitution (alphaEquivalent)

{- | tell whether two expressions have one value, given the declared types of the names in scope.

the comparison follows the computation rules, eta for functions, and proof irrelevance when both
values have a known type in the proposition sort that agrees. it never contracts a path eliminator
that returns a proof, because such a contraction may never end.
-}
areConvertible :: (Identifier -> Maybe Expression) -> Environment -> Expression -> Expression -> Bool
areConvertible declaredType env e1 e2 =
    equalVal (outerScope (fmap (evaluate env) . declaredType)) (evaluate env e1) (evaluate env e2)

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

-- | tells whether two values are proofs of the same proposition.
equalProofs :: TypeScope -> Value -> Value -> Bool
equalProofs scope v1 v2 = case (valueType scope v1, valueType scope v2) of
    (Just ty1, Just ty2) ->
        typeSort scope ty1 == Proposition
            && typeSort scope ty2 == Proposition
            && equalVal scope ty1 ty2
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
        NJ _ left motive baseCase right proof
            | typeSort scope (vApp Explicit (vApp Explicit motive right) (VNeutral proof)) == DataType
            , equalVal scope left right -> Just baseCase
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
            && and [vis1 == vis2 && equalVal scope a1 a2 | ((vis1, a1), (vis2, a2)) <- zip args1 args2]
    (VPrimOp o1 a1, VPrimOp o2 a2) -> o1 == o2 && equalValList scope a1 a2
    (VId a1 x1 y1, VId a2 x2 y2) ->
        equalVal scope a1 a2 && equalVal scope x1 x2 && equalVal scope y1 y2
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
    vis1 == vis2 && equalNeutral scope f1 f2 && equalVal scope a1 a2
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
equalNeutral scope (NCase t1 branches1 env1) (NCase t2 branches2 env2) =
    equalVal scope (VNeutral t1) (VNeutral t2)
        && equalWritten scope (NCase (NHole Nothing) branches1 env1) (NCase (NHole Nothing) branches2 env2)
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
