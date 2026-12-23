{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-11-16
-- modified: 2026-12-23

module TypeChecker.Unify
    ( unify
    , unifySubtype
    , interchangeableProofs
    , instantiateLeadingImplicits
    , resolveInstance
    , resolveOrDeferInstance
    , solvePendingInstances
    , requireNoPendingInstances
    , instanceReady
    ) where

import AST
    ( Expression (..)
    , Identifier (..)
    , UniverseLevel (..)
    , Visibility (..)
    )
import Control.Monad.State.Strict (get, gets, modify, put)
import Control.Monad (foldM, when)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Evaluation (areDefinitionallyEqual)
import Substitution (alphaEquivalent, freeVariables, freshIdentifier, substitute)
import TypeChecker.CaseCongruence (AlignedBranch (..), alignBranches)
import TypeChecker.Irrelevance (proofTypes, withUnknownBinders)
import TypeChecker.Meta
    ( checkPatternSpine
    , freshMeta
    , freshDeclaredMeta
    , markMetaDeclared
    , isLinear
    , pruneMetas
    , solvePattern
    , orderedMetaIds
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
    , weakHeadNormalType
    , typeConstructorContext
    , tryElab
    , catchElab
    )
import TypeChecker.Universe (addUnivConstraint, sortsComparable)

{- | make two expressions definitionally equal, solving metavariables on the way.
universe levels relate through constraints, except that distinct fixed levels,
including the proposition sort and a type universe, are a mismatch.
-}
unify :: Context -> Expression -> Expression -> Elab ()
unify ctx e1 e2 = do
    z1 <- zonk (stripLocated e1)
    z2 <- zonk (stripLocated e2)
    reg <- gets metaRegistry
    let (h1, sp1) = unfoldApp z1
        (h2, sp2) = unfoldApp z2
    case (h1, sp1, h2, sp2) of
        (MetaVar i, [], MetaVar j, [])
            | i == j -> pure ()
            | otherwise ->
                case (Map.lookup i reg, Map.lookup j reg) of
                    (Just infoI, Just infoJ) ->
                        let varsI = Map.keysSet (contextTypes (metaInfoContext infoI))
                            varsJ = Map.keysSet (contextTypes (metaInfoContext infoJ))
                         in if Set.isSubsetOf varsI varsJ
                                then solvePattern ctx j [] (MetaVar i)
                                else
                                    if Set.isSubsetOf varsJ varsI
                                        then solvePattern ctx i [] (MetaVar j)
                                        else do
                                            let commonVars = Set.intersection varsI varsJ
                                                ctxI = metaInfoContext infoI
                                                prunedCtx =
                                                    ctxI
                                                        { contextTypes = Map.filterWithKey (\v _ -> Set.member v commonVars) (contextTypes ctxI)
                                                        , contextLocals = filter (`Set.member` commonVars) (contextLocals ctxI)
                                                        }
                                            zExpI <- zonk (metaInfoExpected infoI)
                                            prunedExp <- pruneMetas i commonVars zExpI
                                            zPrunedExp <- zonk prunedExp
                                            case Set.lookupMin (Set.difference (freeVariables zPrunedExp) commonVars) of
                                                Just escaped -> throwError (ScopeEscapeFailed i escaped (MetaVar j))
                                                Nothing -> do
                                                    kExpr <- freshMeta prunedCtx zPrunedExp
                                                    case kExpr of
                                                        MetaVar kId -> when (metaIsDeclared infoI || metaIsDeclared infoJ) (markMetaDeclared kId)
                                                        _ -> pure ()
                                                    solvePattern ctx i [] kExpr
                                                    solvePattern ctx j [] kExpr
                    _ -> solvePattern ctx i [] (MetaVar j)
        (MetaVar i, _, MetaVar j, _)
            | i == j && sp1 == sp2 -> pure ()
        (MetaVar i, _, _, _)
            | Just spineVars <- checkPatternSpine reg ctx i sp1
            , isLinear spineVars ->
                tryElab (solvePattern ctx i spineVars z2) (unfoldAndRetry z1 z2)
        (_, _, MetaVar j, _)
            | Just spineVars <- checkPatternSpine reg ctx j sp2
            , isLinear spineVars ->
                tryElab (solvePattern ctx j spineVars z1) (unfoldAndRetry z1 z2)
        (Universe l1, [], Universe l2, []) -> case (l1, l2) of
            (UFixed leftLevel, UFixed rightLevel)
                | leftLevel /= rightLevel -> throwError (TypeMismatch (Universe l2) (Universe l1))
            _ -> do
                addUnivConstraint (ULeq l1 l2)
                addUnivConstraint (ULeq l2 l1)
        _ -> do
            settled <- settledWithoutUnfolding ctx z1 z2
            if settled then pure () else unifyStructure z1 z2
  where
    {- | compare two expressions that differ after the quick checks, by their
    outermost structure, falling back to unfolding definitions. a case ignores
    its motive here, as the value comparison it falls back to does. -}
    unifyStructure :: Expression -> Expression -> Elab ()
    unifyStructure z1 z2 = case (z1, z2) of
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
                        unifyUnderBinder ctx d1 (p1, c1) (p2, c2)
                    )
                    (unfoldAndRetry z1 z2)
        (Lambda v1 _ (Just _) _, Lambda v2 _ (Just _) _)
            | v1 == v2
            , null (orderedMetaIds z1)
            , null (orderedMetaIds z2) ->
                agreeOrUnfold z1 z2
        (Lambda visibility param (Just domain) body, other)
            | not (isLambdaExpression other) ->
                tryElab (unifyEta ctx visibility param domain body other False) (unfoldAndRetry z1 z2)
        (other, Lambda visibility param (Just domain) body)
            | not (isLambdaExpression other) ->
                tryElab (unifyEta ctx visibility param domain body other True) (unfoldAndRetry z1 z2)
        (Case _ _ branches1, Case _ _ branches2)
            | null (orderedMetaIds z1)
            , null (orderedMetaIds z2)
            , Just _ <- alignBranches branches1 branches2 ->
                agreeOrUnfold z1 z2
        (Identity, Identity) -> pure ()
        (Reflexivity, Reflexivity) -> pure ()
        (J, J) -> pure ()
        (Quotient left, Quotient right) | left == right -> pure ()
        (VoidType, VoidType) -> pure ()
        (Abort, Abort) -> pure ()
        (ByRun b1, ByRun b2) -> unify ctx b1 b2
        (PrimType p1, PrimType p2) | p1 == p2 -> pure ()
        (Variable x, Variable y) | x == y -> pure ()
        _ -> unfoldAndRetry z1 z2

    {- | compare two functions or two stuck cases that hold no metavariables.

    a comparison that only differs in proofs is settled without unfolding
    anything, and every other pair is unfolded and compared as before. -}
    agreeOrUnfold :: Expression -> Expression -> Elab ()
    agreeOrUnfold z1 z2 = do
        agreed <- agreeUpToProofs ctx z1 z2
        if agreed then pure () else unfoldAndRetry z1 z2

    {- | unfold definitions on both sides and compare again, solving a
    metavariable head when one side has one. -}
    unfoldAndRetry :: Expression -> Expression -> Elab ()
    unfoldAndRetry t1 t2 = do
        let env = contextEnv (typeConstructorContext ctx)
            w1 = weakHeadNormalType ctx t1
            w2 = weakHeadNormalType ctx t2
            (wh1, wsp1) = unfoldApp w1
            (wh2, wsp2) = unfoldApp w2
            fallbackDefEq =
                if not (alphaEquivalent w1 t1) || not (alphaEquivalent w2 t2)
                    then unify ctx w1 w2
                    else
                        if areDefinitionallyEqual env w1 w2
                            then pure ()
                            else throwError (TypeMismatch t2 t1)
        reg <- gets metaRegistry
        case (wh1, wsp1, wh2, wsp2) of
            (MetaVar i, _, _, _)
                | Just spineVars <- checkPatternSpine reg ctx i wsp1
                , isLinear spineVars ->
                    tryElab (solvePattern ctx i spineVars w2) fallbackDefEq
            (_, _, MetaVar j, _)
                | Just spineVars <- checkPatternSpine reg ctx j wsp2
                , isLinear spineVars ->
                    tryElab (solvePattern ctx j spineVars w1) fallbackDefEq
            (Universe l1, [], Universe l2, []) -> do
                addUnivConstraint (ULeq l1 l2)
                addUnivConstraint (ULeq l2 l1)
            _ -> fallbackDefEq

{- | unify a function written as a lambda with any other expression, by the eta rule.

the other expression is applied to a fresh variable of the lambda's domain and the result is
unified with the body of the lambda, so a metavariable on either side can be solved. the flag
tells whether the lambda was the second expression, so the unifier keeps the order of its
arguments. the comparison goes under the binder of the lambda and so ends.
-}
unifyEta :: Context -> Visibility -> Identifier -> Expression -> Expression -> Expression -> Bool -> Elab ()
unifyEta context visibility param domain body other lambdaIsSecond = do
    let fresh = freshIdentifier param (Set.union (freeVariables body) (freeVariables other))
        innerContext = extendContextType fresh domain context
        renamedBody = substitute param (Variable fresh) body
        applied = Application visibility other (Variable fresh)
    if lambdaIsSecond
        then unify innerContext applied renamedBody
        else unify innerContext renamedBody applied

-- | tell whether an expression is a lambda, looking through source locations.
isLambdaExpression :: Expression -> Bool
isLambdaExpression expression = case stripLocated expression of
    Lambda{} -> True
    _ -> False

{- | unify the bodies of two binders over one domain.

the bound names may differ, so both bodies are renamed to one fresh name.
-}
unifyUnderBinder :: Context -> Expression -> (Identifier, Expression) -> (Identifier, Expression) -> Elab ()
unifyUnderBinder context domain (leftName, leftBody) (rightName, rightBody)
    | leftName == rightName = unify (extendContextType leftName domain context) leftBody rightBody
    | otherwise = do
        let fresh = freshIdentifier leftName (Set.union (freeVariables leftBody) (freeVariables rightBody))
        unify
            (extendContextType fresh domain context)
            (substitute leftName (Variable fresh) leftBody)
            (substitute rightName (Variable fresh) rightBody)

{- | tell whether two expressions are equal once proofs are taken as interchangeable.

the walk goes down both expressions together without unfolding any definition
and without solving anything. at each pair it accepts identical terms, then two
proofs of one proposition, then two terms with the same value, and otherwise
needs both to have the same outer form and agree in every part. a pair of
binders agrees when their domains agree and their bodies agree under one
shared name, and a pair of cases when the scrutinees and every branch agree
under the variables the patterns bind. a pair with different forms does not
agree, and the caller falls back to unfolding. because the work at a pair never
repeats the work of its parts, the cost stays small however deep the terms are.
-}
agreeUpToProofs :: Context -> Expression -> Expression -> Elab Bool
agreeUpToProofs context left right
    | alphaEquivalent left right = pure True
    | otherwise = do
        interchangeable <- interchangeableProofs context left right
        if interchangeable || sameValue then pure True else agreeInParts context (stripLocated left) (stripLocated right)
  where
    sameValue = areDefinitionallyEqual (contextEnv (typeConstructorContext context)) left right

-- | tell whether two expressions of one outer form agree in every part.
agreeInParts :: Context -> Expression -> Expression -> Elab Bool
agreeInParts context left right = case (left, right) of
    (Application leftVisibility leftFunction leftArgument, Application rightVisibility rightFunction rightArgument)
        | leftVisibility == rightVisibility ->
            allAgree
                [ agreeUpToProofs context leftFunction rightFunction
                , agreeUpToProofs context leftArgument rightArgument
                ]
    (Lambda leftVisibility leftName (Just leftDomain) leftBody, Lambda rightVisibility rightName (Just rightDomain) rightBody)
        | leftVisibility == rightVisibility -> agreeBinders leftDomain rightDomain (leftName, leftBody) (rightName, rightBody)
    (Pi leftVisibility leftName leftDomain leftBody, Pi rightVisibility rightName rightDomain rightBody)
        | leftVisibility == rightVisibility -> agreeBinders leftDomain rightDomain (leftName, leftBody) (rightName, rightBody)
    (Case leftScrutinee _ leftBranches, Case rightScrutinee _ rightBranches)
        | Just aligned <- alignBranches leftBranches rightBranches ->
            allAgree (agreeUpToProofs context leftScrutinee rightScrutinee : map agreeBranch aligned)
    _ -> pure False
  where
    agreeBinders leftDomain rightDomain leftBinder rightBinder =
        allAgree
            [ agreeUpToProofs context leftDomain rightDomain
            , agreeUnderBinder context leftDomain leftBinder rightBinder
            ]
    agreeBranch branch =
        agreeUpToProofs (withUnknownBinders (alignedBinders branch) context) (alignedLeft branch) (alignedRight branch)

-- | tell whether the bodies of two binders over one domain agree under one shared name.
agreeUnderBinder :: Context -> Expression -> (Identifier, Expression) -> (Identifier, Expression) -> Elab Bool
agreeUnderBinder context domain (leftName, leftBody) (rightName, rightBody)
    | leftName == rightName = agreeUpToProofs (extendContextType leftName domain context) leftBody rightBody
    | otherwise = do
        let fresh = freshIdentifier leftName (Set.union (freeVariables leftBody) (freeVariables rightBody))
        agreeUpToProofs
            (extendContextType fresh domain context)
            (substitute leftName (Variable fresh) leftBody)
            (substitute rightName (Variable fresh) rightBody)

-- | run comparisons in order and stop at the first one that does not agree.
allAgree :: [Elab Bool] -> Elab Bool
allAgree [] = pure True
allAgree (comparison : rest) = do
    agreed <- comparison
    if agreed then allAgree rest else pure False

{- | accept two expressions that need no unfolding to be equal.

this runs before any definition is unfolded, in the order the reference checker
uses: identical terms first, then two proofs of one proposition. it keeps a
comparison of large proofs from walking their definitions. it solves nothing,
so a term holding an unsolved metavariable is left to the structural rules.
-}
settledWithoutUnfolding :: Context -> Expression -> Expression -> Elab Bool
settledWithoutUnfolding context left right
    | alphaEquivalent left right = pure True
    | otherwise = interchangeableProofs context left right

{- | tell whether two expressions are proofs of one proposition.

proofs of the same proposition are definitionally equal. the first expression's
type is read from the context and must live in the proposition sort, and the
second expression's type must unify with it. the unification runs on a copy of
the state, so a failed or successful comparison leaves no trace. anything the
elaborator cannot read, or any unsolved metavariable, answers no.
-}
interchangeableProofs :: Context -> Expression -> Expression -> Elab Bool
interchangeableProofs context left right = do
    solvedLeft <- zonk left
    solvedRight <- zonk right
    case proofTypes context solvedLeft solvedRight of
        Nothing -> pure False
        Just (leftType, rightType) -> do
            saved <- get
            agreed <- catchElab (unify context leftType rightType >> pure True) (const (pure False))
            put saved
            pure agreed

-- | unify an actual type with an expected one, allowing cumulativity among type
-- universes only.
unifySubtype :: Context -> Expression -> Expression -> Elab ()
unifySubtype ctx e1 e2 = do
    z1 <- zonk (stripLocated e1)
    z2 <- zonk (stripLocated e2)
    case (z1, z2) of
        (Universe l1, Universe l2) -> subtypeUniverses l1 l2
        _ -> case (weakHeadNormalType ctx z1, weakHeadNormalType ctx z2) of
            (Universe l1, Universe l2) -> subtypeUniverses l1 l2
            _ -> unify ctx z1 z2

{- | relate two sorts under cumulativity among type universes only.
the proposition sort is below nothing and above nothing, so any pair that
mixes it with a type universe is a mismatch rather than a level constraint.
the first argument is the actual sort and the second the expected one, which
is the order the mismatch diagnostic reports.
-}
subtypeUniverses :: UniverseLevel -> UniverseLevel -> Elab ()
subtypeUniverses actual expected
    | not (sortsComparable actual expected) = throwError (TypeMismatch (Universe expected) (Universe actual))
    | otherwise = addUnivConstraint (ULeq actual expected)

instantiateLeadingImplicits :: Context -> Expression -> Expression -> Elab (Expression, Expression)
instantiateLeadingImplicits context expr exprType = do
    zonkedType <- zonk exprType
    let whnfType = weakHeadNormalType context zonkedType
    case whnfType of
        Pi Implicit param domain codomain -> do
            meta <- freshDeclaredMeta (Just param) context domain
            let newExpr = Application Implicit expr meta
                newType = substitute param meta codomain
            instantiateLeadingImplicits context newExpr newType
        Pi Instance param domain codomain -> do
            instanceExpr <- resolveOrDeferInstance context domain
            let newExpr = Application Instance expr instanceExpr
                newType = substitute param instanceExpr codomain
            instantiateLeadingImplicits context newExpr newType
        _ ->
            pure (expr, zonkedType)

resolveOrDeferInstance :: Context -> Expression -> Elab Expression
resolveOrDeferInstance context domain = do
    ready <- instanceReady context domain
    if ready
        then resolveInstance context domain
        else do
            meta <- freshMeta context domain
            modify (\state -> state{pendingInstances = pendingInstances state ++ [(meta, context, domain)]})
            pure meta

resolveInstance :: Context -> Expression -> Elab Expression
resolveInstance context domain = resolveInstanceDepth context 10 domain

instanceReady :: Context -> Expression -> Elab Bool
instanceReady context constraint = do
    normalized <- zonk constraint
    let (_, args) = unfoldApp normalized
        explicitArgs = [arg | (Explicit, arg) <- args]
    pure $ not (null explicitArgs) && all isReadyArg explicitArgs
  where
    isReadyArg argument =
        let whnf = weakHeadNormalType context argument
            (headExpr, _) = unfoldApp whnf
         in case headExpr of
                MetaVar _ -> False
                _ -> True

solvePendingInstances :: Elab ()
solvePendingInstances = loop (50 :: Int)
  where
    loop 0 = pure ()
    loop fuel = do
        pending <- gets pendingInstances
        modify (\state -> state{pendingInstances = []})
        (remainingRev, progressed) <- foldM solveOne ([], False) pending
        extraPending <- gets pendingInstances
        let nextPending = reverse remainingRev ++ extraPending
        modify (\state -> state{pendingInstances = nextPending})
        if progressed
            then loop (fuel - 1)
            else pure ()

    solveOne (remaining, progressed) (meta, context, constraint) = do
        zConstraint <- zonk constraint
        ready <- instanceReady context zConstraint
        if ready
            then do
                beforeExtra <- length <$> gets pendingInstances
                evidence <- resolveInstance context zConstraint
                unify context meta evidence
                afterExtra <- length <$> gets pendingInstances
                let newAdded = afterExtra > beforeExtra
                pure (remaining, progressed || not newAdded)
            else pure ((meta, context, zConstraint) : remaining, progressed)

requireNoPendingInstances :: Elab ()
requireNoPendingInstances = do
    pending <- gets pendingInstances
    case pending of
        [] -> pure ()
        (_, _, constraint) : _ -> zonk constraint >>= throwError . NoInstanceFound

-- | resolve a type class instance for `domain` (e.g. `Eq Int`, `Ord a`).
-- searches local context (including superclass projections up to depth limit),
-- then global instances (rejecting ambiguous matches).
-- handles constrained instances (`C a => D b`) by recursively resolving the
-- constraint, deferring subgoals whose type arguments still contain unsolved metas.
resolveInstanceDepth :: Context -> Int -> Expression -> Elab Expression
resolveInstanceDepth _ depth dom | depth <= 0 = throwError (NoInstanceFound dom)
resolveInstanceDepth context depth dom = do
    zDom <- zonk dom
    ready <- instanceReady context zDom
    if not ready
        then throwError (NoInstanceFound zDom)
        else case fst (unfoldApp zDom) of
            Variable cn -> do
                mLocal <- findLocalOrSuperclass context depth zDom
                case mLocal of
                    Just evidence -> pure evidence
                    Nothing -> do
                        let candidates = Map.findWithDefault [] cn (contextInstances context)
                        savedState <- get
                        matches <- collectMatches zDom savedState candidates
                        case matches of
                            [] -> put savedState >> throwError (NoInstanceFound zDom)
                            [(_, expr, endState)] -> put endState >> pure expr
                            multiple -> put savedState >> throwError (AmbiguousInstance zDom (map (\(n, _, _) -> n) multiple))
            _ -> throwError (NoInstanceFound zDom)
  where
    collectMatches _ _ [] = pure []
    collectMatches target savedState candidates = go candidates []
      where
        go [] acc = pure (reverse acc)
        go (name : rest) acc = do
            put savedState
            mRes <- tryCandidate context depth name target
            endState <- get
            case mRes of
                Nothing -> go rest acc
                Just expr -> go rest ((name, expr, endState) : acc)

findLocalOrSuperclass :: Context -> Int -> Expression -> Elab (Maybe Expression)
findLocalOrSuperclass context depth dom = do
    direct <- foldM tryDirect Nothing (contextLocals context)
    case direct of
        Just _ -> pure direct
        Nothing ->
            let initialQueue =
                    [ (Variable ident, localType)
                    | ident <- contextLocals context
                    , Just localType <- [Map.lookup ident (contextTypes context)]
                    ]
             in searchSuperclasses depth initialQueue
  where
    tryDirect (Just acc) _ = pure (Just acc)
    tryDirect Nothing ident = case Map.lookup ident (contextTypes context) of
        Nothing -> pure Nothing
        Just localType -> do
            zLocal <- zonk localType
            let localHead = fst (unfoldApp (weakHeadNormalType context zLocal))
                domHead = fst (unfoldApp (weakHeadNormalType context dom))
            case (localHead, domHead) of
                (Variable lc, Variable dc) | lc == dc ->
                    catchElab
                        (unify context zLocal dom >> pure (Just (Variable ident)))
                        (const (pure Nothing))
                _ -> pure Nothing

    searchSuperclasses d _ | d <= 0 = pure Nothing
    searchSuperclasses _ [] = pure Nothing
    searchSuperclasses d queue = step queue []
      where
        step [] nextQueue = searchSuperclasses (d - 1) nextQueue
        step ((dictExpr, dictType) : rest) nextQueue = do
            zDictType <- zonk dictType
            let (headExpr, _) = unfoldApp (weakHeadNormalType context zDictType)
            case headExpr of
                Variable clsName -> do
                    let superProjs = Map.findWithDefault [] clsName (contextClassSuperclasses context)
                    probeProjs dictExpr zDictType superProjs nextQueue rest
                _ -> step rest nextQueue

        probeProjs _ _ [] nextQueue rest = step rest nextQueue
        probeProjs dictExpr dictType (projName : projs) nextQueue rest =
            case Map.lookup projName (contextTypes context) of
                Nothing -> probeProjs dictExpr dictType projs nextQueue rest
                Just projType -> do
                    mDerived <- deriveSuper projName projType dictExpr dictType
                    case mDerived of
                        Nothing -> probeProjs dictExpr dictType projs nextQueue rest
                        Just (superExpr, superType) -> do
                            matched <- catchElab
                                (unify context superType dom >> pure True)
                                (const (pure False))
                            if matched
                                then pure (Just superExpr)
                                else probeProjs dictExpr dictType projs (nextQueue ++ [(superExpr, superType)]) rest

    deriveSuper projName projType dictExpr dictType =
        catchElab
            (do
                saved <- get
                (appliedProj, piType) <- instantiateImplicit (Variable projName) projType
                case weakHeadNormalType context piType of
                    Pi Instance _ clsDom superCod -> do
                        unify context clsDom dictType
                        zExpr <- zonk (Application Instance appliedProj dictExpr)
                        zType <- zonk superCod
                        pure (Just (zExpr, zType))
                    _ -> put saved >> pure Nothing
            )
            (const (pure Nothing))

    instantiateImplicit expr ty = do
        normalized <- zonk ty
        let whnf = weakHeadNormalType context normalized
        case whnf of
            Pi Implicit param domain codomain -> do
                meta <- freshDeclaredMeta Nothing context domain
                instantiateImplicit (Application Implicit expr meta) (substitute param meta codomain)
            _ -> pure (expr, whnf)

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
        let whnf = weakHeadNormalType context normalized
        case whnf of
            Pi Implicit param domain codomain -> do
                meta <- freshDeclaredMeta (Just param) context domain
                instantiateCandidate (Application Implicit expr meta) (substitute param meta codomain)
            _ -> pure (expr, whnf)

    peelInstances expr ty constraints = do
        normalized <- zonk ty
        let whnf = weakHeadNormalType context normalized
        case whnf of
            Pi Instance param constraint codomain ->
                peelInstances expr codomain (constraints ++ [(param, constraint)])
            _ -> pure (constraints, whnf)

    resolveConstraint (expr, substitutions) (param, rawConstraint) = do
        let constraint = foldr (uncurry substitute) rawConstraint substitutions
        zonkedConstraint <- zonk constraint
        ready <- instanceReady context zonkedConstraint
        if ready
            then do
                evidence <- resolveInstanceDepth context (depth - 1) zonkedConstraint
                pure (Application Instance expr evidence, substitutions ++ [(param, evidence)])
            else do
                subMeta <- freshMeta context zonkedConstraint
                modify (\state -> state{pendingInstances = pendingInstances state ++ [(subMeta, context, zonkedConstraint)]})
                pure (Application Instance expr subMeta, substitutions ++ [(param, subMeta)])
