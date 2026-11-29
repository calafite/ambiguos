{-# LANGUAGE OverloadedStrings #-}

module TypeChecker.Unify
    ( unify
    , instantiateLeadingImplicits
    , resolveInstance
    , solvePendingInstances
    ) where

import AST
    ( Expression (..)
    , Identifier (..)
    , Visibility (..)
    )
import Control.Monad.State.Strict (gets, modify)
import Control.Monad (foldM)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Evaluation (areDefinitionallyEqual, evaluateWeakHeadNormalForm)
import Substitution (freeVariables, freshIdentifier, substitute)
import TypeChecker.Meta
    ( checkPatternSpine
    , freshMeta
    , isLinear
    , solvePattern
    , stripLocated
    , unfoldApp
    , zonk
    )
import TypeChecker.Types
    ( Context (..)
    , Elab
    , ElabState (..)
    , MetaInfo (..)
    , TypeError (..)
    , UnivConstraint (..)
    , extendContextType
    , throwError
    , typeConstructorContext
    , tryElab
    , catchElab
    )
import TypeChecker.Universe (addUnivConstraint)

unify :: Context -> Expression -> Expression -> Elab ()
unify ctx e1 e2 = do
    z1 <- zonk (stripLocated e1)
    z2 <- zonk (stripLocated e2)
    let (h1, sp1) = unfoldApp z1
        (h2, sp2) = unfoldApp z2
    case (h1, sp1, h2, sp2) of
        (MetaVar i, [], MetaVar j, [])
            | i == j -> pure ()
            | otherwise -> do
                reg <- gets metaRegistry
                case (Map.lookup i reg, Map.lookup j reg) of
                    (Just infoI, Just infoJ) ->
                        let varsI = Map.keysSet (contextTypes (metaInfoContext infoI))
                            varsJ = Map.keysSet (contextTypes (metaInfoContext infoJ))
                         in if Set.isSubsetOf varsI varsJ
                                then solvePattern ctx j [] (MetaVar i)
                                else solvePattern ctx i [] (MetaVar j)
                    _ -> solvePattern ctx i [] (MetaVar j)
        (MetaVar i, _, MetaVar j, _)
            | i == j && sp1 == sp2 -> pure ()
        (MetaVar i, _, _, _)
            | Just spineVars <- checkPatternSpine sp1
            , isLinear spineVars ->
                tryElab (solvePattern ctx i spineVars z2) (unfoldAndRetry z1 z2)
        (_, _, MetaVar j, _)
            | Just spineVars <- checkPatternSpine sp2
            , isLinear spineVars ->
                tryElab (solvePattern ctx j spineVars z1) (unfoldAndRetry z1 z2)
        (Universe l1, [], Universe l2, []) -> do
            addUnivConstraint (ULeq l1 l2)
            pure ()
        _ -> case (z1, z2) of
            (Application v1 f1 a1, Application v2 f2 a2)
                | v1 == v2 ->
                    tryElab
                        ( do
                            unify ctx f1 f2
                            unify ctx a1 a2
                        )
                        (unfoldAndRetry z1 z2)
            (Pi v1 p1 d1 c1, Pi v2 p2 d2 c2)
                | v1 == v2 ->
                    tryElab
                        ( do
                            unify ctx d1 d2
                            if p1 == p2
                                then unify (extendContextType p1 d1 ctx) c1 c2
                                else do
                                    let fresh = freshIdentifier p1 (Set.union (freeVariables c1) (freeVariables c2))
                                        extCtx = extendContextType fresh d1 ctx
                                    unify extCtx (substitute p1 (Variable fresh) c1) (substitute p2 (Variable fresh) c2)
                        )
                        (unfoldAndRetry z1 z2)
            (Identity, Identity) -> pure ()
            (Reflexivity, Reflexivity) -> pure ()
            (J, J) -> pure ()
            (VoidType, VoidType) -> pure ()
            (Abort, Abort) -> pure ()
            (Variable x, Variable y) | x == y -> pure ()
            _ -> unfoldAndRetry z1 z2
  where
    unfoldAndRetry :: Expression -> Expression -> Elab ()
    unfoldAndRetry t1 t2 = do
        let env = contextEnv (typeConstructorContext ctx)
            w1 = evaluateWeakHeadNormalForm env t1
            w2 = evaluateWeakHeadNormalForm env t2
            (wh1, wsp1) = unfoldApp w1
            (wh2, wsp2) = unfoldApp w2
            fallbackDefEq =
                if w1 /= t1 || w2 /= t2
                    then unify ctx w1 w2
                    else
                        if areDefinitionallyEqual env w1 w2
                            then pure ()
                            else throwError (TypeMismatch t2 t1)
        case (wh1, wsp1, wh2, wsp2) of
            (MetaVar i, _, _, _)
                | Just spineVars <- checkPatternSpine wsp1
                , isLinear spineVars ->
                    tryElab (solvePattern ctx i spineVars w2) fallbackDefEq
            (_, _, MetaVar j, _)
                | Just spineVars <- checkPatternSpine wsp2
                , isLinear spineVars ->
                    tryElab (solvePattern ctx j spineVars w1) fallbackDefEq
            (Universe l1, [], Universe l2, []) -> do
                addUnivConstraint (ULeq l1 l2)
                pure ()
            _ -> fallbackDefEq

instantiateLeadingImplicits :: Context -> Expression -> Expression -> Elab (Expression, Expression)
instantiateLeadingImplicits context expr exprType = do
    zonkedType <- zonk exprType
    let env = contextEnv (typeConstructorContext context)
        whnfType = evaluateWeakHeadNormalForm env zonkedType
    case whnfType of
        Pi Implicit param domain codomain -> do
            meta <- freshMeta context domain
            let newExpr = Application Implicit expr meta
                newType = substitute param meta codomain
            instantiateLeadingImplicits context newExpr newType
        Pi Instance param domain codomain -> do
            ready <- instanceReady context domain
            instanceExpr <- if ready
                then resolveInstance context domain
                else do
                    meta <- freshMeta context domain
                    modify (\state -> state{pendingInstances = pendingInstances state ++ [(meta, context, domain)]})
                    pure meta
            let newExpr = Application Instance expr instanceExpr
                newType = substitute param instanceExpr codomain
            instantiateLeadingImplicits context newExpr newType
        _ ->
            pure (expr, zonkedType)

resolveInstance :: Context -> Expression -> Elab Expression
resolveInstance context domain = resolveInstanceDepth context 10 domain

instanceReady :: Context -> Expression -> Elab Bool
instanceReady context constraint = do
    normalized <- zonk constraint
    let (_, args) = unfoldApp normalized
    case [arg | (Explicit, arg) <- args] of
        [] -> pure False
        argument : _ -> do
            let env = contextEnv (typeConstructorContext context)
                whnf = evaluateWeakHeadNormalForm env argument
                (headExpr, _) = unfoldApp whnf
            pure $ case headExpr of
                MetaVar _ -> False
                _ -> True

solvePendingInstances :: Elab ()
solvePendingInstances = loop
  where
    loop = do
        pending <- gets pendingInstances
        modify (\state -> state{pendingInstances = []})
        (remaining, progressed) <- foldM solveOne ([], False) pending
        modify (\state -> state{pendingInstances = reverse remaining})
        if progressed
            then loop
            else case reverse remaining of
                [] -> pure ()
                (_, _, constraint) : _ -> zonk constraint >>= throwError . NoInstanceFound

    solveOne (remaining, progressed) (meta, context, constraint) = do
        ready <- instanceReady context constraint
        if ready
            then do
                evidence <- resolveInstance context constraint
                unify context meta evidence
                pure (remaining, True)
            else pure ((meta, context, constraint) : remaining, progressed)

-- | Resolve a type class instance for `domain` (e.g. `Eq Int`, `Ord a`).
-- Handles constrained instances (`C a => D b`) by recursively resolving the
-- constraint, with a depth limit to avoid non-terminating resolution.
resolveInstanceDepth :: Context -> Int -> Expression -> Elab Expression
resolveInstanceDepth _ 0 dom = throwError (NoInstanceFound dom)
resolveInstanceDepth context depth dom =
    case depth <= 0 of
        True -> throwError (NoInstanceFound dom)
        False -> do
            let (headExpr, _) = unfoldApp dom
                mClass = case headExpr of
                    Variable n -> Just n
                    _ -> Nothing
            case mClass of
                Nothing -> throwError (NoInstanceFound dom)
                Just cn -> do
                    local <- foldM
                        (\acc ident -> case acc of
                            Just _ -> pure acc
                            Nothing -> case Map.lookup ident (contextTypes context) of
                                Nothing -> pure Nothing
                                Just localType ->
                                    catchElab
                                        (unify context localType dom >> pure (Just (Variable ident)))
                                        (const (pure Nothing)))
                        Nothing
                        (contextLocals context ++ filter (`notElem` contextLocals context) (Map.keys (contextTypes context)))
                    case local of
                        Just evidence -> pure evidence
                        Nothing -> do
                            let candidates = Map.findWithDefault [] cn (contextInstances context)
                            result <- foldM (\acc name -> case acc of
                                Just _ -> pure acc
                                Nothing -> tryCandidate context depth name dom) Nothing candidates
                            case result of
                                Just expr -> pure expr
                                Nothing -> throwError (NoInstanceFound dom)

tryCandidate :: Context -> Int -> Identifier -> Expression -> Elab (Maybe Expression)
tryCandidate context depth name dom = do
    let mTy = Map.lookup name (contextTypes context)
    case mTy of
        Nothing -> pure Nothing
        Just ty -> catchElab
            (do
                (candidateExpr, candidateType) <- instantiateCandidate (Variable name) ty
                (constraints, instanceHead) <- peelInstances candidateExpr candidateType []
                unify context instanceHead dom
                (dictExpr, _) <- foldM resolveConstraint (candidateExpr, []) constraints
                pure (Just dictExpr)
            )
            (\_ -> pure Nothing)
  where
    instantiateCandidate expr ty = do
        normalized <- zonk ty
        let whnf = evaluateWeakHeadNormalForm (contextEnv (typeConstructorContext context)) normalized
        case whnf of
            Pi Implicit param domain codomain -> do
                meta <- freshMeta context domain
                instantiateCandidate (Application Implicit expr meta) (substitute param meta codomain)
            _ -> pure (expr, whnf)

    peelInstances expr ty constraints = do
        normalized <- zonk ty
        let whnf = evaluateWeakHeadNormalForm (contextEnv (typeConstructorContext context)) normalized
        case whnf of
            Pi Instance param constraint codomain ->
                peelInstances expr codomain (constraints ++ [(param, constraint)])
            _ -> pure (constraints, whnf)

    resolveConstraint (expr, substitutions) (param, rawConstraint) = do
        let constraint = foldr (uncurry substitute) rawConstraint substitutions
        zonkedConstraint <- zonk constraint
        evidence <- resolveInstanceDepth context (depth - 1) zonkedConstraint
        pure (Application Instance expr evidence, substitutions ++ [(param, evidence)])
