{-# LANGUAGE OverloadedStrings #-}

module Evaluation.Equality
    ( areDefinitionallyEqual
    , equalVal
    , maybeEqual
    , equalClosure
    , equalNeutral
    , equalPackedCons
    , equalValList
    ) where

import AST (Expression, Identifier (..), Literal (..), Visibility (..))
import qualified Data.Map.Strict as Map
import Data.Set (Set)
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import Evaluation.Eval (evaluate, instantiateClosure)
import Evaluation.Quote (environmentFreeVariables, quoteNeutral)
import Evaluation.Value (Closure (..), Environment, Neutral (..), Value (..))
import Substitution (alphaEquivalent, freeVariables, freshIdentifier)

areDefinitionallyEqual :: Environment -> Expression -> Expression -> Bool
areDefinitionallyEqual env e1 e2 =
    let v1 = evaluate env e1
        v2 = evaluate env e2
        usedVars =
            Map.keysSet env
                `Set.union` freeVariables e1
                `Set.union` freeVariables e2
     in equalVal usedVars v1 v2

equalVal :: Set Identifier -> Value -> Value -> Bool
equalVal usedVars v1 v2 = case (v1, v2) of
    (VUniverse i, VUniverse j) -> i == j
    (VVoidType, VVoidType) -> True
    (VPrimType t1, VPrimType t2) -> t1 == t2
    (VLit (LitFloat a), VLit (LitFloat b)) -> (isNaN a && isNaN b) || a == b
    (VLit (LitString s), VCon (Identifier "[]") args)
        | null [v | (Explicit, v) <- args] -> Text.null s
    (VCon (Identifier "[]") args, VLit (LitString s))
        | null [v | (Explicit, v) <- args] -> Text.null s
    (VLit (LitString s), VCon (Identifier ":") args) -> equalPackedCons usedVars s args
    (VCon (Identifier ":") args, VLit (LitString s)) -> equalPackedCons usedVars s args
    (VLit l1, VLit l2) -> l1 == l2
    (VCon c1 args1, VCon c2 args2) ->
        c1 == c2
            && length args1 == length args2
            && and [vis1 == vis2 && equalVal usedVars a1 a2 | ((vis1, a1), (vis2, a2)) <- zip args1 args2]
    (VPrimOp o1 a1, VPrimOp o2 a2) -> o1 == o2 && equalValList usedVars a1 a2
    (VId a1 x1 y1, VId a2 x2 y2) ->
        equalVal usedVars a1 a2 && equalVal usedVars x1 x2 && equalVal usedVars y1 y2
    (VRefl a1 x1, VRefl a2 x2) ->
        equalVal usedVars a1 a2 && equalVal usedVars x1 x2
    (VLambda vis1 param1 ty1 clos1, VLambda vis2 param2 ty2 clos2) ->
        vis1 == vis2
            && maybeEqual (equalVal usedVars) ty1 ty2
            && equalClosure usedVars param1 clos1 param2 clos2
    (VPi vis1 param1 dom1 clos1, VPi vis2 param2 dom2 clos2) ->
        vis1 == vis2
            && equalVal usedVars dom1 dom2
            && equalClosure usedVars param1 clos1 param2 clos2
    (VPrimIdentity args1, VPrimIdentity args2) ->
        equalValList usedVars args1 args2
    (VPrimReflexivity args1, VPrimReflexivity args2) ->
        equalValList usedVars args1 args2
    (VPrimJ args1, VPrimJ args2) ->
        equalValList usedVars args1 args2
    (VPrimAbort args1, VPrimAbort args2) ->
        equalValList usedVars args1 args2
    (VNeutral n1, VNeutral n2) -> equalNeutral usedVars n1 n2
    _ -> False

maybeEqual :: (a -> b -> Bool) -> Maybe a -> Maybe b -> Bool
maybeEqual _ Nothing Nothing = True
maybeEqual eq (Just x) (Just y) = eq x y
maybeEqual _ _ _ = False

equalClosure :: Set Identifier -> Identifier -> Closure -> Identifier -> Closure -> Bool
equalClosure usedVars param1 clos1@(Closure _ body1 env1) param2 clos2@(Closure _ body2 env2) =
    let usedVars' =
            Set.unions
                [ usedVars
                , Set.singleton param1
                , Set.singleton param2
                , Map.keysSet env1
                , Map.keysSet env2
                , freeVariables body1
                , freeVariables body2
                , environmentFreeVariables env1
                , environmentFreeVariables env2
                ]
        fresh = freshIdentifier (Identifier "x") usedVars'
        argument = VNeutral (NVar fresh)
     in equalVal (Set.insert fresh usedVars') (instantiateClosure clos1 argument) (instantiateClosure clos2 argument)

equalNeutral :: Set Identifier -> Neutral -> Neutral -> Bool
equalNeutral _ (NVar x) (NVar y) = x == y
equalNeutral _ (NMetaVar i) (NMetaVar j) = i == j
equalNeutral _ (NHole x) (NHole y) = x == y
equalNeutral usedVars (NApp f1 vis1 a1) (NApp f2 vis2 a2) =
    vis1 == vis2 && equalNeutral usedVars f1 f2 && equalVal usedVars a1 a2
equalNeutral usedVars (NJ a1 x1 p1 d1 y1 prf1) (NJ a2 x2 p2 d2 y2 prf2) =
    and [ equalVal usedVars a1 a2
        , equalVal usedVars x1 x2
        , equalVal usedVars p1 p2
        , equalVal usedVars d1 d2
        , equalVal usedVars y1 y2
        , equalNeutral usedVars prf1 prf2
        ]
equalNeutral usedVars (NAbort t1 v1) (NAbort t2 v2) =
    equalVal usedVars t1 t2 && equalNeutral usedVars v1 v2
equalNeutral usedVars (NStuck x) (NStuck y) = equalVal usedVars x y
equalNeutral usedVars (NPrimOp o1 as1) (NPrimOp o2 as2) =
    o1 == o2 && equalValList usedVars as1 as2
equalNeutral usedVars c1@(NCase t1 _ _) c2@(NCase t2 _ _) =
    equalNeutral usedVars t1 t2 && alphaEquivalent (quoteNeutral usedVars c1) (quoteNeutral usedVars c2)
equalNeutral _ _ _ = False

equalPackedCons :: Set Identifier -> Text -> [(Visibility, Value)] -> Bool
equalPackedCons usedVars s args =
    case (Text.uncons s, [v | (Explicit, v) <- args]) of
        (Just (c, rest), [headVal, tailVal]) ->
            equalVal usedVars (VLit (LitChar c)) headVal
                && equalVal usedVars (VLit (LitString rest)) tailVal
        _ -> False

equalValList :: Set Identifier -> [Value] -> [Value] -> Bool
equalValList _ [] [] = True
equalValList usedVars (a : as) (b : bs) =
    equalVal usedVars a b && equalValList usedVars as bs
equalValList _ _ _ = False
