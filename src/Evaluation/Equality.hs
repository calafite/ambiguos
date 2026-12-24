{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-11-29
-- modified: 2026-12-23
module Evaluation.Equality
    ( areDefinitionallyEqual
    ) where

import AST (Expression, Identifier (..), Literal (..), Visibility (..))
import Data.Text (Text)
import qualified Data.Text as Text
import Evaluation.Eval (evaluate, instantiateClosure, vApp)
import Evaluation.Quote (quoteNeutralPair)
import Evaluation.Value (Closure, Environment, Neutral (..), Value (..))
import GHC.Float (castDoubleToWord64)
import Substitution (alphaEquivalent)

-- | Definitional equality check with semantic eta-conversion.
areDefinitionallyEqual :: Environment -> Expression -> Expression -> Bool
areDefinitionallyEqual env e1 e2 =
    equalVal 0 (evaluate env e1) (evaluate env e2)

-- | compare two values, first contracting a path eliminator stuck on a proof between equal ends.
equalVal :: Int -> Value -> Value -> Bool
equalVal depth v1 v2
    | Just reduced <- contractPath depth v1 = equalVal depth reduced v2
    | Just reduced <- contractPath depth v2 = equalVal depth v1 reduced
    | otherwise = equalStructure depth v1 v2

{- | contract a path eliminator whose proof is stuck, when its two ends are equal.

every proof of an identity between equal ends is the reflexivity proof, so the
eliminator computes to its base case whatever the proof is. a stuck
proof between ends that differ leaves the value alone, so an assumed identity
never moves a value across types. the contraction also sees through the
applications that follow the eliminator.
-}
contractPath :: Int -> Value -> Maybe Value
contractPath depth value = case value of
    VNeutral neutral -> contractNeutral neutral
    _ -> Nothing
  where
    contractNeutral neutral = case neutral of
        NJ _ left _ baseCase right _
            | equalVal depth left right -> Just baseCase
        NApp function visibility argument -> do
            contracted <- contractNeutral function
            Just (vApp visibility contracted argument)
        _ -> Nothing

-- | compare two values that need no path contraction.
equalStructure :: Int -> Value -> Value -> Bool
equalStructure depth v1 v2 = case (v1, v2) of
    (VGlued n1 u1, VGlued n2 u2) ->
        equalNeutral depth n1 n2 || equalVal depth u1 u2
    (VGlued n1 u1, VNeutral n2) ->
        equalNeutral depth n1 n2 || equalVal depth u1 v2
    (VNeutral n1, VGlued n2 u2) ->
        equalNeutral depth n1 n2 || equalVal depth v1 u2
    (VGlued _ u1, _) -> equalVal depth u1 v2
    (_, VGlued _ u2) -> equalVal depth v1 u2
    (VUniverse i, VUniverse j) -> i == j
    (VVoidType, VVoidType) -> True
    (VPrimType t1, VPrimType t2) -> t1 == t2
    (VLit (LitFloat a), VLit (LitFloat b)) -> sameFloat a b
    (VLit (LitString s), VCon (Identifier "[]") args)
        | null [v | (Explicit, v) <- args] -> Text.null s
    (VCon (Identifier "[]") args, VLit (LitString s))
        | null [v | (Explicit, v) <- args] -> Text.null s
    (VLit (LitString s), VCon (Identifier ":") args) -> equalPackedCons depth s args
    (VCon (Identifier ":") args, VLit (LitString s)) -> equalPackedCons depth s args
    (VLit l1, VLit l2) -> l1 == l2
    (VCon c1 args1, VCon c2 args2) ->
        c1 == c2
            && length args1 == length args2
            && and [vis1 == vis2 && equalVal depth a1 a2 | ((vis1, a1), (vis2, a2)) <- zip args1 args2]
    (VPrimOp o1 a1, VPrimOp o2 a2) -> o1 == o2 && equalValList depth a1 a2
    (VId a1 x1 y1, VId a2 x2 y2) ->
        equalVal depth a1 a2 && equalVal depth x1 x2 && equalVal depth y1 y2
    (VRefl a1 x1, VRefl a2 x2) ->
        equalVal depth a1 a2 && equalVal depth x1 x2
    (VLambda vis1 _ ty1 clos1, VLambda vis2 _ ty2 clos2) ->
        vis1 == vis2
            && domainsAgree depth ty1 ty2
            && equalClosure depth clos1 clos2
    (VLambda visibility _ _ closure, other) -> equalEta depth visibility closure other
    (other, VLambda visibility _ _ closure) -> equalEta depth visibility closure other
    (VPi vis1 _ dom1 clos1, VPi vis2 _ dom2 clos2) ->
        vis1 == vis2
            && equalVal depth dom1 dom2
            && equalClosure depth clos1 clos2
    (VPrimIdentity args1, VPrimIdentity args2) ->
        equalValList depth args1 args2
    (VPrimReflexivity args1, VPrimReflexivity args2) ->
        equalValList depth args1 args2
    (VPrimJ args1, VPrimJ args2) ->
        equalValList depth args1 args2
    (VPrimAbort args1, VPrimAbort args2) ->
        equalValList depth args1 args2
    (VPrimQuotient constant1 args1, VPrimQuotient constant2 args2) ->
        constant1 == constant2 && equalValList depth args1 args2
    (VAxiom constant1, VAxiom constant2) -> constant1 == constant2
    (VNeutral n1, VNeutral n2) -> equalNeutral depth n1 n2
    _ -> False

{- | compare a lambda with a value that is not one, by eta conversion.

a function is equal to the lambda that applies it to its argument, so the body of the
lambda is compared with the other value applied to a fresh variable. the comparison
goes under the binder of the lambda and so ends, whatever the other value is, and a
stuck term, a constructor that still waits for arguments and a definition all
count as functions here, since the terms compared are well typed.
-}
equalEta :: Int -> Visibility -> Closure -> Value -> Bool
equalEta depth visibility closure other =
    let argument = VNeutral (NLevel depth)
     in equalVal (depth + 1) (instantiateClosure closure argument) (vApp visibility other argument)

sameFloat :: Double -> Double -> Bool
sameFloat a b = (isNaN a && isNaN b) || castDoubleToWord64 a == castDoubleToWord64 b

{- | compare the written domains of two lambdas.

a lambda whose domain was never written, such as the solution of a metavariable
by pattern unification, takes the domain of the other side, since two functions
that are compared have the same type. two written domains must agree.
-}
domainsAgree :: Int -> Maybe Value -> Maybe Value -> Bool
domainsAgree depth (Just left) (Just right) = equalVal depth left right
domainsAgree _ _ _ = True

equalClosure :: Int -> Closure -> Closure -> Bool
equalClosure depth clos1 clos2 =
    let argument = VNeutral (NLevel depth)
     in equalVal (depth + 1) (instantiateClosure clos1 argument) (instantiateClosure clos2 argument)

equalNeutral :: Int -> Neutral -> Neutral -> Bool
equalNeutral _ (NVar x) (NVar y) = x == y
equalNeutral _ (NLevel l1) (NLevel l2) = l1 == l2
equalNeutral _ (NMetaVar i) (NMetaVar j) = i == j
equalNeutral _ (NHole x) (NHole y) = x == y
equalNeutral depth (NApp f1 vis1 a1) (NApp f2 vis2 a2) =
    vis1 == vis2 && equalNeutral depth f1 f2 && equalVal depth a1 a2
equalNeutral depth (NJ a1 x1 p1 d1 y1 _) (NJ a2 x2 p2 d2 y2 _) =
    and [ equalVal depth a1 a2
        , equalVal depth x1 x2
        , equalVal depth p1 p2
        , equalVal depth d1 d2
        , equalVal depth y1 y2
        ]
equalNeutral depth (NQuotLift a1 r1 b1 f1 _ q1) (NQuotLift a2 r2 b2 f2 _ q2) =
    and [ equalVal depth a1 a2
        , equalVal depth r1 r2
        , equalVal depth b1 b2
        , equalVal depth f1 f2
        , equalNeutral depth q1 q2
        ]
equalNeutral depth (NAbort t1 v1) (NAbort t2 v2) =
    equalVal depth t1 t2 && equalNeutral depth v1 v2
equalNeutral depth (NStuck x) (NStuck y) = equalVal depth x y
equalNeutral depth (NPrimOp o1 as1) (NPrimOp o2 as2) =
    o1 == o2 && equalValList depth as1 as2
equalNeutral depth (NByRun v1) (NByRun v2) =
    equalVal depth v1 v2
equalNeutral depth c1@(NCase t1 _ _) c2@(NCase t2 _ _) =
    equalNeutral depth t1 t2
        && let (e1, e2) = quoteNeutralPair depth c1 c2
            in alphaEquivalent e1 e2
equalNeutral _ _ _ = False

equalPackedCons :: Int -> Text -> [(Visibility, Value)] -> Bool
equalPackedCons depth s args =
    case (Text.uncons s, [v | (Explicit, v) <- args]) of
        (Just (c, rest), [headVal, tailVal]) ->
            equalVal depth (VLit (LitChar c)) headVal
                && equalVal depth (VLit (LitString rest)) tailVal
        _ -> False

equalValList :: Int -> [Value] -> [Value] -> Bool
equalValList _ [] [] = True
equalValList depth (a : as) (b : bs) =
    equalVal depth a b && equalValList depth as bs
equalValList _ _ _ = False
