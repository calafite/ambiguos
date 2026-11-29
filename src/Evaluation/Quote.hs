{-# LANGUAGE OverloadedStrings #-}

module Evaluation.Quote
    ( quote
    , quoteNeutral
    , evaluateWeakHeadNormalForm
    , normalize
    ) where

import AST (CaseBranch (..), Expression (..), Guard (..), GuardedRhs (..), Identifier (..), Visibility (..))
import qualified Data.Map.Strict as Map
import Data.Set (Set)
import qualified Data.Set as Set
import Evaluation.Eval (evaluate, instantiateClosure)
import Evaluation.Value (Closure (..), Environment, Neutral (..), Value (..), binderMarker)
import Substitution (freeVariables, freshIdentifier, patternBindings, statementBindings, substitute)

-- | Quotation: convert a semantic value back to an expression.
quote :: Set Identifier -> Value -> Expression
quote usedVars val = case val of
    VUniverse lvl -> Universe lvl
    VPi vis param dom clos ->
        let (param', body) = quoteBinder usedVars param clos
         in Pi vis param' (quote usedVars dom) body
    VLambda vis param mType clos ->
        let (param', body) = quoteBinder usedVars param clos
         in Lambda vis param' (fmap (quote usedVars) mType) body
    VCon con args ->
        foldl (\acc (vis, a) -> Application vis acc (quote usedVars a)) (Variable con) args
    VId a x y ->
        Application Explicit
            (Application Explicit
                (Application Explicit Identity (quote usedVars a))
                (quote usedVars x))
            (quote usedVars y)
    VRefl a x ->
        Application Explicit
            (Application Explicit Reflexivity (quote usedVars a))
            (quote usedVars x)
    VPrimJ args ->
        foldl (Application Explicit) J (map (quote usedVars) args)
    VPrimAbort args ->
        foldl (Application Explicit) Abort (map (quote usedVars) args)
    VPrimIdentity args ->
        foldl (Application Explicit) Identity (map (quote usedVars) args)
    VPrimReflexivity args ->
        foldl (Application Explicit) Reflexivity (map (quote usedVars) args)
    VPrimOp operation args ->
        foldl (Application Explicit) (PrimOp operation) (map (quote usedVars) args)
    VLit lit -> Literal lit
    VPrimType pt -> PrimType pt
    VVoidType -> VoidType
    VNeutral neu -> quoteNeutral usedVars neu
    VMetaVar _ -> Hole Nothing
    VHole _ -> Hole Nothing

quoteBinder :: Set Identifier -> Identifier -> Closure -> (Identifier, Expression)
quoteBinder usedVars param clos =
    let marker = freshIdentifier binderMarker usedVars
        body = quote (Set.insert marker usedVars) (instantiateClosure clos (VNeutral (NVar marker)))
        bodyVars = Set.delete marker (freeVariables body)
        param' = if Set.member param bodyVars then freshIdentifier param bodyVars else param
     in (param', substitute marker (Variable param') body)

quoteNeutral :: Set Identifier -> Neutral -> Expression
quoteNeutral usedVars neutralTerm = case neutralTerm of
    NVar x -> Variable x
    NMetaVar i -> MetaVar i
    NHole _ -> Hole Nothing
    NApp neu vis arg ->
        Application vis (quoteNeutral usedVars neu) (quote usedVars arg)
    NCase target branches env ->
        let shell = Case (Hole Nothing) Nothing branches
            branchVars = freeVariables shell
            binders = Set.fromList (concatMap branchBinders branches)
            needed =
                [ (name, quote usedVars value)
                | (name, value) <- Map.toList env
                , Set.member name branchVars
                , not (isSelfBinding name value)
                , not (isRecursiveDefinition name value)
                ]
            avoid = Set.unions (usedVars : branchVars : binders : Map.keysSet env : map (freeVariables . snd) needed)
            (_, placeholders) = foldl pickPlaceholder (avoid, []) needed
            pickPlaceholder (used, acc) (name, replacement) =
                let placeholder = freshIdentifier (Identifier "_env") used
                 in (Set.insert placeholder used, (name, placeholder, replacement) : acc)
            renamed = foldl (\acc (name, placeholder, _) -> substitute name (Variable placeholder) acc) shell placeholders
            closed = foldl (\acc (_, placeholder, replacement) -> substitute placeholder replacement acc) renamed placeholders
         in case closed of
                Case _ ann branches' -> Case (quoteNeutral usedVars target) ann branches'
                other -> other
    NJ a x p d y prf ->
        foldl (Application Explicit) J
            [ quote usedVars a
            , quote usedVars x
            , quote usedVars p
            , quote usedVars d
            , quote usedVars y
            , quoteNeutral usedVars prf
            ]
    NAbort ty v ->
        Application Explicit (Application Explicit Abort (quote usedVars ty)) (quoteNeutral usedVars v)
    NStuck v -> quote usedVars v
    NPrimOp operation args -> foldl (Application Explicit) (PrimOp operation) (map (quote usedVars) args)

isSelfBinding :: Identifier -> Value -> Bool
isSelfBinding name value = case value of
    VNeutral (NVar other) -> other == name
    _ -> False

isRecursiveDefinition :: Identifier -> Value -> Bool
isRecursiveDefinition name value = case value of
    VLambda _ param _ (Closure closureParameter body closureEnvironment) ->
        case Map.lookup name closureEnvironment of
            Just (VLambda _ param' _ (Closure closureParameter' body' _)) ->
                param == param' && closureParameter == closureParameter' && body == body'
            _ -> False
    _ -> False

branchBinders :: CaseBranch -> [Identifier]
branchBinders (CaseBranch pat rhss wheres) =
    patternBindings pat
        ++ concat [patternBindings guardPattern | GuardedRhs guards _ <- rhss, PatGuard guardPattern _ <- guards]
        ++ concatMap statementBindings wheres

-- | Evaluates an expression to weak head normal form.
evaluateWeakHeadNormalForm :: Environment -> Expression -> Expression
evaluateWeakHeadNormalForm env expr =
    quote (Map.keysSet env `Set.union` freeVariables expr) (evaluate env expr)

-- | Fully normalizes an expression (evaluates under binders).
normalize :: Environment -> Expression -> Expression
normalize env expr =
    quote (Map.keysSet env `Set.union` freeVariables expr) (evaluate env expr)

-- | Definitional equality check with semantic eta-conversion.
