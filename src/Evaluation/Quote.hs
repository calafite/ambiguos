{-# LANGUAGE OverloadedStrings #-}

{-
author: Walter Linhares
created: 2026-11-29
modified: 2026-12-26
-}

module Evaluation.Quote (
    quote,
    quoteNeutral,
    quoteNeutralPair,
    evaluateWeakHeadNormalForm,
    normalize,
) where

import AST (AccessConstant (..), CaseBranch (..), Clause (..), Expression (..), Guard (..), GuardedRhs (..), Identifier (..), Literal (..), Pattern (..), PrimOp, QuotientConstant (..), Statement (..), Visibility (..))
import Control.Monad (when)
import Data.IORef (IORef, modifyIORef', newIORef, readIORef)
import Data.IntMap.Strict (IntMap)
import qualified Data.IntMap.Strict as IntMap
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Set (Set)
import qualified Data.Set as Set
import qualified Data.Text as Text
import Evaluation.Eval (evaluate, instantiateClosure)
import Evaluation.Primitive (primitiveArity, primitiveVisibilities)
import Evaluation.Value (Closure (..), Environment, Neutral (..), Value (..), branchContainsAccessFix, castsAreErased, environmentLookup, environmentNames, exprContainsAccessFix, expressionMentions, globalReachesAccessFix, isGlobalBinding, stmtContainsAccessFix, stmtMentions, unwrapGlued)
import SourceResolution (resolveExpression)
import Substitution (freeVariables, freshIdentifier, patternBindings, statementBindings, substitute, substituteAll)
import System.IO.Unsafe (unsafePerformIO)
import System.Mem.StableName (StableName, hashStableName, makeStableName)

-- | controls whether quotation still checks for accessibility recursion.
data QuoteMode
    = CheckAccessFix
    | NoAccessFix
    deriving (Eq)

data QuoteResult = QuoteResult
    { qrFreeVars :: !(Set Identifier)
    , qrBlocked :: !(Map Int (Set Identifier))
    , qrBuild :: !(Map Int Identifier -> Expression)
    }

-- | creates a quote result with no free names or blocked levels.
pureQR :: Expression -> QuoteResult
pureQR expr = QuoteResult Set.empty Map.empty (const expr)

-- | applies an expression transformation after the quoted result is built.
mapQR :: (Expression -> Expression) -> QuoteResult -> QuoteResult
mapQR f res = res{qrBuild = f . qrBuild res}

-- | combines quote results while merging their free names and blocked levels.
combineQR :: (Expression -> Expression -> Expression) -> QuoteResult -> QuoteResult -> QuoteResult
combineQR f r1 r2 =
    QuoteResult
        (Set.union (qrFreeVars r1) (qrFreeVars r2))
        (Map.unionWith Set.union (qrBlocked r1) (qrBlocked r2))
        (\lvlMap -> f (qrBuild r1 lvlMap) (qrBuild r2 lvlMap))

-- | builds an explicit application spine from quoted arguments.
foldAppExplicit :: Expression -> [QuoteResult] -> QuoteResult
foldAppExplicit headExpr =
    foldl (combineQR (Application Explicit)) (pureQR headExpr)

-- | builds the application of a primitive operation, whose type arguments are hidden.
foldPrimitive :: PrimOp -> [QuoteResult] -> QuoteResult
foldPrimitive operation args =
    foldl (\function (visibility, argument) -> combineQR (Application visibility) function argument) (pureQR (PrimOp operation)) (zip (primitiveVisibilities operation) args)

-- | quotes a semantic value and resolves every binder in the output expression.
quote :: Set Identifier -> Value -> Expression
quote _ val = resolveExpression (qrBuild (quoteAt 0 val) Map.empty)

-- | quotes a value at a depth while retaining neutral level dependencies.
quoteAt :: Int -> Value -> QuoteResult
quoteAt = quoteAtWith CheckAccessFix

-- | quotes a value at a depth while tracking whether accessibility recursion is still possible.
quoteAtWith :: QuoteMode -> Int -> Value -> QuoteResult
quoteAtWith mode depth val = case val of
    VUniverse lvl -> pureQR (Universe lvl)
    VPi vis param dom clos ->
        let domRes = quoteAtWith mode depth dom
            (param', bodyFree, bodyBlocked, buildBody) = quoteBinder mode depth param clos
         in QuoteResult
                (Set.union (qrFreeVars domRes) bodyFree)
                (Map.unionWith Set.union (qrBlocked domRes) bodyBlocked)
                (\lvlMap -> Pi vis param' (qrBuild domRes lvlMap) (buildBody lvlMap))
    VLambda vis param mType clos
        | mode == NoAccessFix || not (castsAreErased (closureEnv clos)) ->
            let mTypeRes = fmap (quoteAtWith mode depth) mType
                (param', bodyFree, bodyBlocked, buildBody) = quoteBinder mode depth param clos
                typeFree = maybe Set.empty qrFreeVars mTypeRes
                typeBlocked = maybe Map.empty qrBlocked mTypeRes
             in QuoteResult
                    (Set.union typeFree bodyFree)
                    (Map.unionWith Set.union typeBlocked bodyBlocked)
                    (\lvlMap -> Lambda vis param' (fmap (\r -> qrBuild r lvlMap) mTypeRes) (buildBody lvlMap))
        | lambdaCanReachAccessFix mType clos ->
            quoteRuntimeRoot depth val
        | otherwise ->
            let mTypeRes = fmap (quoteAtWith NoAccessFix depth) mType
                (param', bodyFree, bodyBlocked, buildBody) = quoteBinder NoAccessFix depth param clos
                typeFree = maybe Set.empty qrFreeVars mTypeRes
                typeBlocked = maybe Map.empty qrBlocked mTypeRes
             in QuoteResult
                    (Set.union typeFree bodyFree)
                    (Map.unionWith Set.union typeBlocked bodyBlocked)
                    (\lvlMap -> Lambda vis param' (fmap (\r -> qrBuild r lvlMap) mTypeRes) (buildBody lvlMap))
    VCon con args ->
        foldl
            (\acc (vis, a) -> combineQR (Application vis) acc (quoteAtWith mode depth a))
            (pureQR (Variable con))
            args
    VId a x y ->
        foldAppExplicit Identity [quoteAtWith mode depth a, quoteAtWith mode depth x, quoteAtWith mode depth y]
    VRefl a x ->
        foldAppExplicit Reflexivity [quoteAtWith mode depth a, quoteAtWith mode depth x]
    VPrimJ args ->
        foldAppExplicit J (map (quoteAtWith mode depth) args)
    VPrimAbort args ->
        foldAppExplicit Abort (map (quoteAtWith mode depth) args)
    VPrimQuotient constant args ->
        foldAppExplicit (Quotient constant) (map (quoteAtWith mode depth) args)
    VPrimAccess constant args ->
        foldAppExplicit (Access constant) (map (quoteAtWith mode depth) args)
    VPrimAccessRun args ->
        foldAppExplicit (Access AccessFix) (map (quoteAtWith mode depth) args)
    VPrimAccessRec{} ->
        quoteRuntimeRoot depth val
    VAxiom constant -> pureQR (Axiom constant)
    VPrimIdentity args ->
        foldAppExplicit Identity (map (quoteAtWith mode depth) args)
    VPrimReflexivity args ->
        foldAppExplicit Reflexivity (map (quoteAtWith mode depth) args)
    VPrimOp operation args ->
        foldPrimitive operation (map (quoteAtWith mode depth) args)
    VLit lit -> pureQR (Literal lit)
    VPrimType pt -> pureQR (PrimType pt)
    VVoidType -> pureQR VoidType
    VNeutral neu -> quoteNeutralResWith mode depth neu
    VGlued neu unfolded
        | isRuntimeLocal neu ->
            if mode == NoAccessFix
                then quoteAtWith NoAccessFix depth unfolded
                else
                    if neutralCanReachAccessFix neu
                        then quoteRuntimeRoot depth val
                        else quoteAtWith NoAccessFix depth unfolded
        | isLocalName neu || isBlockedOnEliminator unfolded ->
            quoteNeutralResWith mode depth neu
        | otherwise ->
            quoteAtWith mode depth unfolded
    VMetaVar _ -> pureQR (Hole Nothing)
    VHole _ -> pureQR (Hole Nothing)

-- | opens a closure at a fresh level and builds its corresponding binder.
quoteBinder ::
    QuoteMode ->
    Int ->
    Identifier ->
    Closure ->
    (Identifier, Set Identifier, Map Int (Set Identifier), Map Int Identifier -> Expression)
quoteBinder mode depth param clos =
    let bodyRes = quoteAtWith mode (depth + 1) (instantiateClosure clos (VNeutral (NLevel depth)))
        bodyFree = qrFreeVars bodyRes
        blockedForDepth = Map.findWithDefault Set.empty depth (qrBlocked bodyRes)
        avoid = Set.union bodyFree blockedForDepth
        param' = if Set.member param avoid then freshIdentifier param avoid else param
        remainingBlocked = Map.map (Set.insert param') (Map.delete depth (qrBlocked bodyRes))
     in (param', bodyFree, remainingBlocked, \lvlMap -> qrBuild bodyRes (Map.insert depth param' lvlMap))

-- | quotes a neutral term without introducing surrounding binders.
quoteNeutral :: Set Identifier -> Neutral -> Expression
quoteNeutral _ neutralTerm = qrBuild (quoteNeutralRes 0 neutralTerm) Map.empty

-- | quotes two neutrals with one shared level-name allocation.
quoteNeutralPair :: Int -> Neutral -> Neutral -> (Expression, Expression)
quoteNeutralPair depth n1 n2 =
    let r1 = quoteNeutralRes depth n1
        r2 = quoteNeutralRes depth n2
        avoid =
            Set.unions
                [ qrFreeVars r1
                , qrFreeVars r2
                , Map.foldr Set.union Set.empty (qrBlocked r1)
                , Map.foldr Set.union Set.empty (qrBlocked r2)
                ]
        lvlMap = pickLevelNames depth avoid
     in (qrBuild r1 lvlMap, qrBuild r2 lvlMap)

-- | assigns fresh display names to levels while avoiding existing names.
pickLevelNames :: Int -> Set Identifier -> Map Int Identifier
pickLevelNames depth initialAvoid =
    snd (foldl step (initialAvoid, Map.empty) [0 .. depth - 1])
  where
    step (used, acc) lvl =
        let name = freshIdentifier (Identifier ("_l" <> Text.pack (show lvl))) used
         in (Set.insert name used, Map.insert lvl name acc)

-- | quotes neutral variables, applications, and eliminators at a given depth.
quoteNeutralRes :: Int -> Neutral -> QuoteResult
quoteNeutralRes depth neutralTerm = case neutralTerm of
    NVar x -> QuoteResult (Set.singleton x) Map.empty (const (Variable x))
    NLevel lvl ->
        QuoteResult
            Set.empty
            (Map.singleton lvl Set.empty)
            (\lvlMap -> Variable (Map.findWithDefault (Identifier ("_l" <> Text.pack (show lvl))) lvl lvlMap))
    NMetaVar i -> pureQR (MetaVar i)
    NHole _ -> pureQR (Hole Nothing)
    NApp neu vis arg ->
        combineQR (Application vis) (quoteNeutralRes depth neu) (quoteAt depth arg)
    NCase target branches env ->
        let printedTarget = case target of
                NStuck (VGlued neu _) -> neu
                _ -> target
         in quoteNeutralCase depth printedTarget branches env
    NJ a x p d y prf ->
        foldAppExplicit
            J
            [ quoteAt depth a
            , quoteAt depth x
            , quoteAt depth p
            , quoteAt depth d
            , quoteAt depth y
            , quoteNeutralRes depth prf
            ]
    NQuotLift carrier relation target function respect quotient ->
        foldAppExplicit
            (Quotient QuotientLift)
            [ quoteAt depth carrier
            , quoteAt depth relation
            , quoteAt depth target
            , quoteAt depth function
            , quoteAt depth respect
            , quoteNeutralRes depth quotient
            ]
    NAccessFix a r c f x h ->
        foldAppExplicit (Access AccessFix) (map (quoteAt depth) [a, r, c, f, x, h])
    NAbort ty v ->
        combineQR
            (Application Explicit)
            (mapQR (Application Explicit Abort) (quoteAt depth ty))
            (quoteNeutralRes depth v)
    NStuck v -> quoteAt depth v
    NPrimOp operation args ->
        foldPrimitive operation (map (quoteAt depth) args)
    NByRun inner ->
        mapQR ByRun (quoteAt depth inner)
    NLocal name statements env ->
        quoteNeutralCase depth blockTarget (blockBranches name statements) env

{- | what a local definition is matched on when it is written out.
a block has no form of its own outside of a branch, so it is written as a match on a number whose one
branch fits always, holds the block and returns the name. that evaluates to the same definition again.
-}
blockTarget :: Neutral
blockTarget = NStuck (VLit (LitInt 0))

-- | the one branch of the match described above.
blockBranches :: Identifier -> [Statement] -> [CaseBranch]
blockBranches name statements = [CaseBranch PatWild [GuardedRhs [] (Variable name)] statements]

-- | tells whether a stuck term is a local definition itself, which must stay folded, since its body mentions it again.
isLocalName :: Neutral -> Bool
isLocalName neutral = case neutral of
    NLocal{} -> True
    _ -> False

-- | tells whether a stuck term is a local recursive definition kept folded at run time.
isRuntimeLocal :: Neutral -> Bool
isRuntimeLocal neutral = case neutral of
    NLocal _ _ env -> castsAreErased env
    _ -> False

-- | quotes a neutral term under a quotation mode, preserving no-fix propagation.
quoteNeutralResWith :: QuoteMode -> Int -> Neutral -> QuoteResult
quoteNeutralResWith CheckAccessFix depth neutralTerm = quoteNeutralRes depth neutralTerm
quoteNeutralResWith NoAccessFix depth neutralTerm = case neutralTerm of
    NVar x -> QuoteResult (Set.singleton x) Map.empty (const (Variable x))
    NLevel lvl ->
        QuoteResult
            Set.empty
            (Map.singleton lvl Set.empty)
            (\lvlMap -> Variable (Map.findWithDefault (Identifier ("_l" <> Text.pack (show lvl))) lvl lvlMap))
    NMetaVar i -> pureQR (MetaVar i)
    NHole _ -> pureQR (Hole Nothing)
    NApp neu vis arg ->
        combineQR (Application vis) (quoteNeutralResWith NoAccessFix depth neu) (quoteAtWith NoAccessFix depth arg)
    NCase target branches env ->
        let printedTarget = case target of
                NStuck (VGlued neu _) -> neu
                _ -> target
         in quoteNeutralCaseWith NoAccessFix depth printedTarget branches env
    NJ a x p d y prf ->
        foldAppExplicit
            J
            [ quoteAtWith NoAccessFix depth a
            , quoteAtWith NoAccessFix depth x
            , quoteAtWith NoAccessFix depth p
            , quoteAtWith NoAccessFix depth d
            , quoteAtWith NoAccessFix depth y
            , quoteNeutralResWith NoAccessFix depth prf
            ]
    NQuotLift carrier relation target function respect quotient ->
        foldAppExplicit
            (Quotient QuotientLift)
            [ quoteAtWith NoAccessFix depth carrier
            , quoteAtWith NoAccessFix depth relation
            , quoteAtWith NoAccessFix depth target
            , quoteAtWith NoAccessFix depth function
            , quoteAtWith NoAccessFix depth respect
            , quoteNeutralResWith NoAccessFix depth quotient
            ]
    NAccessFix a r c f x h ->
        foldAppExplicit (Access AccessFix) (map (quoteAtWith NoAccessFix depth) [a, r, c, f, x, h])
    NAbort ty v ->
        combineQR
            (Application Explicit)
            (mapQR (Application Explicit Abort) (quoteAtWith NoAccessFix depth ty))
            (quoteNeutralResWith NoAccessFix depth v)
    NStuck v -> quoteAtWith NoAccessFix depth v
    NPrimOp operation args ->
        foldPrimitive operation (map (quoteAtWith NoAccessFix depth) args)
    NByRun inner ->
        mapQR ByRun (quoteAtWith NoAccessFix depth inner)
    NLocal name statements env ->
        quoteNeutralCaseWith NoAccessFix depth blockTarget (blockBranches name statements) env

-- | memoization tables for linear-time reachability over shared local runtime values.
data ReachMemo = ReachMemo
    { reachResults :: !(IORef (IntMap [(StableName Value, Bool)]))
    , reachActive :: !(IORef (IntMap [StableName Value]))
    }

-- | allocates empty memoization tables for a single reachability traversal.
newReachMemo :: IO ReachMemo
newReachMemo = ReachMemo <$> newIORef IntMap.empty <*> newIORef IntMap.empty

-- | looks up an entry keyed by stable name inside a hash-bucketed map.
lookupStable :: StableName Value -> IntMap [(StableName Value, a)] -> Maybe a
lookupStable sn table = lookup sn (IntMap.findWithDefault [] (hashStableName sn) table)

-- | inserts an entry keyed by stable name into a hash-bucketed map.
insertStable :: StableName Value -> a -> IntMap [(StableName Value, a)] -> IntMap [(StableName Value, a)]
insertStable sn val = IntMap.insertWith (++) (hashStableName sn) [(sn, val)]

-- | replaces the entry for a stable name inside a hash-bucketed map.
updateStable :: StableName Value -> a -> IntMap [(StableName Value, a)] -> IntMap [(StableName Value, a)]
updateStable sn val =
    IntMap.insertWith
        (\_ existing -> (sn, val) : filter ((/= sn) . fst) existing)
        (hashStableName sn)
        [(sn, val)]

-- | checks whether a stable name is present in the active recursion set.
memberStable :: StableName Value -> IntMap [StableName Value] -> Bool
memberStable sn table = sn `elem` IntMap.findWithDefault [] (hashStableName sn) table

-- | adds a stable name to the active recursion set.
insertActive :: StableName Value -> IntMap [StableName Value] -> IntMap [StableName Value]
insertActive sn = IntMap.insertWith (++) (hashStableName sn) [sn]

-- | removes a stable name from the active recursion set.
deleteActive :: StableName Value -> IntMap [StableName Value] -> IntMap [StableName Value]
deleteActive sn = IntMap.adjust (filter (/= sn)) (hashStableName sn)

-- | checks whether a lambda domain annotation or closure can reach accessibility recursion.
lambdaCanReachAccessFix :: Maybe Value -> Closure -> Bool
lambdaCanReachAccessFix mType clos = unsafePerformIO $ do
    memo <- newReachMemo
    mTypeReached <- case mType of
        Just ty -> fst <$> valueCanReachIO memo ty
        Nothing -> pure False
    if mTypeReached
        then pure True
        else fst <$> closureCanReachIO memo clos

-- | checks whether a neutral term can reach accessibility recursion.
neutralCanReachAccessFix :: Neutral -> Bool
neutralCanReachAccessFix neu = unsafePerformIO $ do
    memo <- newReachMemo
    fst <$> neutralCanReachIO memo neu

-- | tests a list of items for reachability while tracking cycle encounters.
anyReachIO :: (a -> IO (Bool, Bool)) -> [a] -> IO (Bool, Bool)
anyReachIO check = go False
  where
    go hitCycle [] = pure (False, hitCycle)
    go hitCycle (item : rest) = do
        (reached, childCycle) <- check item
        if reached
            then pure (True, False)
            else go (hitCycle || childCycle) rest

{- | tests whether any free variable in an environment can reach accessibility
recursion, using the precomputed global set for globals and memoized traversal
for captured local values.
-}
envVarsCanReachIO :: ReachMemo -> Set Identifier -> Environment -> IO (Bool, Bool)
envVarsCanReachIO memo vars env
    | any (\name -> globalReachesAccessFix name env) names = pure (True, False)
    | otherwise = anyReachIO checkLocal names
  where
    names = Set.toList vars
    checkLocal name
        | isGlobalBinding name env = pure (False, False)
        | otherwise = case environmentLookup name env of
            Just value -> valueCanReachIO memo value
            Nothing -> pure (False, False)

-- | checks whether a closure can reach accessibility recursion without revisiting shared values.
closureCanReachIO :: ReachMemo -> Closure -> IO (Bool, Bool)
closureCanReachIO memo (Closure cParam cBody cEnv)
    | exprContainsAccessFix cBody = pure (True, False)
    | otherwise = envVarsCanReachIO memo (Set.delete cParam (expressionMentions cBody)) cEnv

-- | checks whether a semantic value can reach accessibility recursion, memoizing each heap node.
valueCanReachIO :: ReachMemo -> Value -> IO (Bool, Bool)
valueCanReachIO memo val = do
    sn <- val `seq` makeStableName val
    cached <- lookupStable sn <$> readIORef (reachResults memo)
    case cached of
        Just result -> pure (result, False)
        Nothing -> do
            active <- memberStable sn <$> readIORef (reachActive memo)
            if active
                then pure (False, True)
                else do
                    modifyIORef' (reachActive memo) (insertActive sn)
                    (reached, hitCycle) <- valueChildrenCanReachIO memo val
                    modifyIORef' (reachActive memo) (deleteActive sn)
                    when (reached || not hitCycle) $
                        modifyIORef' (reachResults memo) (insertStable sn reached)
                    pure (reached, hitCycle)

-- | checks direct reachability and immediate children of a semantic value.
valueChildrenCanReachIO :: ReachMemo -> Value -> IO (Bool, Bool)
valueChildrenCanReachIO memo value = case value of
    VPi _ _ dom clos -> do
        (domReached, domCycle) <- valueCanReachIO memo dom
        if domReached
            then pure (True, False)
            else do
                (closReached, closCycle) <- closureCanReachIO memo clos
                pure (closReached, domCycle || closCycle)
    VLambda _ _ mType clos -> do
        (typeReached, typeCycle) <- case mType of
            Just ty -> valueCanReachIO memo ty
            Nothing -> pure (False, False)
        if typeReached
            then pure (True, False)
            else do
                (closReached, closCycle) <- closureCanReachIO memo clos
                pure (closReached, typeCycle || closCycle)
    VCon _ args -> anyReachIO (valueCanReachIO memo . snd) args
    VId a x y -> anyReachIO (valueCanReachIO memo) [a, x, y]
    VRefl a x -> anyReachIO (valueCanReachIO memo) [a, x]
    VPrimJ args -> anyReachIO (valueCanReachIO memo) args
    VPrimAbort args -> anyReachIO (valueCanReachIO memo) args
    VPrimQuotient _ args -> anyReachIO (valueCanReachIO memo) args
    VPrimAccess AccessFix _ -> pure (True, False)
    VPrimAccess _ args -> anyReachIO (valueCanReachIO memo) args
    VPrimAccessRun _ -> pure (True, False)
    VPrimAccessRec{} -> pure (True, False)
    VPrimIdentity args -> anyReachIO (valueCanReachIO memo) args
    VPrimReflexivity args -> anyReachIO (valueCanReachIO memo) args
    VPrimOp _ args -> anyReachIO (valueCanReachIO memo) args
    VNeutral neu -> neutralCanReachIO memo neu
    VGlued neu unfolded
        | isLocalName neu -> neutralCanReachIO memo neu
        | otherwise -> do
            (neuReached, neuCycle) <- neutralCanReachIO memo neu
            if neuReached
                then pure (True, False)
                else do
                    (unfoldedReached, unfoldedCycle) <- valueCanReachIO memo unfolded
                    pure (unfoldedReached, neuCycle || unfoldedCycle)
    _ -> pure (False, False)

-- | checks whether a neutral term can reach accessibility recursion.
neutralCanReachIO :: ReachMemo -> Neutral -> IO (Bool, Bool)
neutralCanReachIO memo neutral = case neutral of
    NApp fn _ arg -> do
        (fnReached, fnCycle) <- neutralCanReachIO memo fn
        if fnReached
            then pure (True, False)
            else do
                (argReached, argCycle) <- valueCanReachIO memo arg
                pure (argReached, fnCycle || argCycle)
    NCase target branches env -> do
        (targetReached, targetCycle) <- neutralCanReachIO memo target
        if targetReached
            then pure (True, False)
            else
                if any branchContainsAccessFix branches
                    then pure (True, False)
                    else do
                        let branchVars = expressionMentions (Case (Hole Nothing) Nothing branches)
                        (envReached, envCycle) <- envVarsCanReachIO memo branchVars env
                        pure (envReached, targetCycle || envCycle)
    NJ a x p d y prf -> do
        (argsReached, argsCycle) <- anyReachIO (valueCanReachIO memo) [a, x, p, d, y]
        if argsReached
            then pure (True, False)
            else do
                (prfReached, prfCycle) <- neutralCanReachIO memo prf
                pure (prfReached, argsCycle || prfCycle)
    NQuotLift c r t f resp q -> do
        (argsReached, argsCycle) <- anyReachIO (valueCanReachIO memo) [c, r, t, f, resp]
        if argsReached
            then pure (True, False)
            else do
                (qReached, qCycle) <- neutralCanReachIO memo q
                pure (qReached, argsCycle || qCycle)
    NAccessFix{} -> pure (True, False)
    NAbort ty v -> do
        (tyReached, tyCycle) <- valueCanReachIO memo ty
        if tyReached
            then pure (True, False)
            else do
                (vReached, vCycle) <- neutralCanReachIO memo v
                pure (vReached, tyCycle || vCycle)
    NStuck v -> valueCanReachIO memo v
    NPrimOp _ args -> anyReachIO (valueCanReachIO memo) args
    NByRun inner -> valueCanReachIO memo inner
    NLocal _ statements env ->
        if any stmtContainsAccessFix statements
            then pure (True, False)
            else
                let localNames = Set.fromList (concatMap statementBindings statements)
                    outerVars = Set.difference (Set.unions (map stmtMentions statements)) localNames
                 in envVarsCanReachIO memo outerVars env
    _ -> pure (False, False)

-- | state for linear-size runtime quoting with let-sharing of repeated values.
data RuntimeQuoteState = RuntimeQuoteState
    { rqMemo :: !ReachMemo
    , rqCounts :: !(IntMap [(StableName Value, Int)])
    , rqShared :: !(IORef (IntMap [(StableName Value, Identifier)]))
    , rqBindings :: !(IORef [(Identifier, QuoteResult)])
    , rqNextId :: !(IORef Int)
    }

{- | quotes a runtime value that can reach accessibility recursion, lifting any
shared compound subvalue referenced more than once into a local let binding so
printing stays linear in the size of the heap graph.
-}
quoteRuntimeRoot :: Int -> Value -> QuoteResult
quoteRuntimeRoot depth rootVal = unsafePerformIO $ do
    memo <- newReachMemo
    countsRef <- newIORef IntMap.empty
    countRootValue memo countsRef rootVal
    counts <- readIORef countsRef
    sharedRef <- newIORef IntMap.empty
    bindingsRef <- newIORef []
    nextIdRef <- newIORef 0
    let st = RuntimeQuoteState memo counts sharedRef bindingsRef nextIdRef
    rootRes <- quoteRuntimeValueBody st depth rootVal
    bindings <- reverse <$> readIORef bindingsRef
    pure (wrapSharedLets bindings rootRes)

-- | tells whether a compound semantic value should be shared when referenced more than once.
isShareableValue :: Value -> Bool
isShareableValue val = case val of
    VLambda{} -> True
    VCon _ args -> not (null args)
    VId{} -> True
    VRefl{} -> True
    VPrimJ args -> not (null args)
    VPrimAbort args -> not (null args)
    VPrimQuotient _ args -> not (null args)
    VPrimAccess _ args -> not (null args)
    VPrimAccessRun args -> not (null args)
    VPrimAccessRec{} -> True
    VPrimIdentity args -> not (null args)
    VPrimReflexivity args -> not (null args)
    VPrimOp _ args -> not (null args)
    VNeutral neu -> case neu of
        NVar{} -> False
        NLevel{} -> False
        NMetaVar{} -> False
        NHole{} -> False
        _ -> True
    VGlued{} -> True
    _ -> False

-- | seeds reference counting from the root value without marking the root itself for lifting.
countRootValue :: ReachMemo -> IORef (IntMap [(StableName Value, Int)]) -> Value -> IO ()
countRootValue memo countsRef rootVal = do
    sn <- rootVal `seq` makeStableName rootVal
    modifyIORef' countsRef (insertStable sn 1)
    countRuntimeValueChildren memo countsRef rootVal

-- | records one or more references to a value and walks its children only on the first visit.
addValueCount :: ReachMemo -> IORef (IntMap [(StableName Value, Int)]) -> Int -> Value -> IO ()
addValueCount memo countsRef mult val
    | mult <= 0 || not (isShareableValue val) = pure ()
    | otherwise = do
        sn <- val `seq` makeStableName val
        counts <- readIORef countsRef
        case lookupStable sn counts of
            Just existing ->
                modifyIORef' countsRef (updateStable sn (existing + mult))
            Nothing -> do
                modifyIORef' countsRef (insertStable sn mult)
                countRuntimeValueChildren memo countsRef val

-- | walks the immediate runtime children of a value to tally shared references.
countRuntimeValueChildren :: ReachMemo -> IORef (IntMap [(StableName Value, Int)]) -> Value -> IO ()
countRuntimeValueChildren memo countsRef val = case val of
    VPi _ _ dom _ -> addValueCount memo countsRef 1 dom
    VLambda _ _ mType clos -> do
        maybe (pure ()) (addValueCount memo countsRef 1) mType
        when (castsAreErased (closureEnv clos)) $ do
            mTypeReach <- maybe (pure False) (fmap fst . valueCanReachIO memo) mType
            canReach <-
                if mTypeReach
                    then pure True
                    else fst <$> closureCanReachIO memo clos
            when canReach $ do
                let cEnv = closureEnv clos
                    occMap = Map.delete (closureParam clos) (exprVarCounts (closureBody clos))
                mapM_ (countLocalBinding cEnv) (Map.toList occMap)
    VCon _ args -> mapM_ (addValueCount memo countsRef 1 . snd) args
    VId a x y -> mapM_ (addValueCount memo countsRef 1) [a, x, y]
    VRefl a x -> mapM_ (addValueCount memo countsRef 1) [a, x]
    VPrimJ args -> mapM_ (addValueCount memo countsRef 1) args
    VPrimAbort args -> mapM_ (addValueCount memo countsRef 1) args
    VPrimQuotient _ args -> mapM_ (addValueCount memo countsRef 1) args
    VPrimAccess _ args -> mapM_ (addValueCount memo countsRef 1) args
    VPrimAccessRun args -> mapM_ (addValueCount memo countsRef 1) args
    VPrimAccessRec carrier relation motive functional args ->
        mapM_ (addValueCount memo countsRef 1) ([carrier, relation, motive, functional] ++ args)
    VPrimIdentity args -> mapM_ (addValueCount memo countsRef 1) args
    VPrimReflexivity args -> mapM_ (addValueCount memo countsRef 1) args
    VPrimOp _ args -> mapM_ (addValueCount memo countsRef 1) args
    VNeutral neu -> countRuntimeNeutral memo countsRef neu
    VGlued neu unfolded
        | isRuntimeLocal neu || isLocalName neu || isBlockedOnEliminator unfolded ->
            countRuntimeNeutral memo countsRef neu
        | otherwise ->
            addValueCount memo countsRef 1 unfolded
    _ -> pure ()
  where
    countLocalBinding env (name, mult)
        | isGlobalBinding name env = pure ()
        | otherwise = case environmentLookup name env of
            Just value | not (isSelfBinding name value) -> addValueCount memo countsRef mult value
            _ -> pure ()

-- | tallies shared value references inside a neutral term.
countRuntimeNeutral :: ReachMemo -> IORef (IntMap [(StableName Value, Int)]) -> Neutral -> IO ()
countRuntimeNeutral memo countsRef neu = case neu of
    NApp fn _ arg -> do
        countRuntimeNeutral memo countsRef fn
        addValueCount memo countsRef 1 arg
    NCase target branches env -> do
        let printedTarget = case target of
                NStuck (VGlued inner _) -> inner
                _ -> target
        countRuntimeNeutral memo countsRef printedTarget
        let occMap = exprVarCounts (Case (Hole Nothing) Nothing branches)
        mapM_ (countCaseBinding env) (Map.toList occMap)
    NJ a x p d y prf -> do
        mapM_ (addValueCount memo countsRef 1) [a, x, p, d, y]
        countRuntimeNeutral memo countsRef prf
    NQuotLift c r t f resp q -> do
        mapM_ (addValueCount memo countsRef 1) [c, r, t, f, resp]
        countRuntimeNeutral memo countsRef q
    NAccessFix a r c f x h -> mapM_ (addValueCount memo countsRef 1) [a, r, c, f, x, h]
    NAbort ty v -> do
        addValueCount memo countsRef 1 ty
        countRuntimeNeutral memo countsRef v
    NStuck v -> addValueCount memo countsRef 1 v
    NPrimOp _ args -> mapM_ (addValueCount memo countsRef 1) args
    NByRun inner -> addValueCount memo countsRef 1 inner
    NLocal name statements env ->
        countRuntimeNeutral memo countsRef (NCase blockTarget (blockBranches name statements) env)
    _ -> pure ()
  where
    countCaseBinding env (name, mult) = case environmentLookup name env of
        Just value
            | not (isSelfBinding name value) && not (isRecursiveDefinition name value) ->
                addValueCount memo countsRef mult value
        _ -> pure ()

-- | quotes a value inside a runtime root, emitting a shared let reference when used more than once.
quoteSharedValue :: RuntimeQuoteState -> Int -> Value -> IO QuoteResult
quoteSharedValue st depth val
    | not (isShareableValue val) = quoteRuntimeValueBody st depth val
    | otherwise = do
        sn <- val `seq` makeStableName val
        case lookupStable sn (rqCounts st) of
            Just count | count >= 2 -> do
                shared <- readIORef (rqShared st)
                case lookupStable sn shared of
                    Just ph -> pure (QuoteResult (Set.singleton ph) Map.empty (const (Variable ph)))
                    Nothing -> do
                        defRes <- quoteRuntimeValueBody st depth val
                        idx <- readIORef (rqNextId st)
                        modifyIORef' (rqNextId st) (+ 1)
                        let ph = Identifier ("_share#" <> Text.pack (show idx))
                        modifyIORef' (rqShared st) (insertStable sn ph)
                        modifyIORef' (rqBindings st) ((ph, defRes) :)
                        pure (QuoteResult (Set.singleton ph) Map.empty (const (Variable ph)))
            _ -> quoteRuntimeValueBody st depth val

-- | quotes the body of a value inside a runtime accessibility-reaching root.
quoteRuntimeValueBody :: RuntimeQuoteState -> Int -> Value -> IO QuoteResult
quoteRuntimeValueBody st depth val = case val of
    VUniverse lvl -> pure (pureQR (Universe lvl))
    VPi vis param dom clos -> do
        domRes <- quoteSharedValue st depth dom
        let (param', bodyFree, bodyBlocked, buildBody) = quoteBinder CheckAccessFix depth param clos
        pure $
            QuoteResult
                (Set.union (qrFreeVars domRes) bodyFree)
                (Map.unionWith Set.union (qrBlocked domRes) bodyBlocked)
                (\lvlMap -> Pi vis param' (qrBuild domRes lvlMap) (buildBody lvlMap))
    VLambda vis param mType clos -> do
        mTypeRes <- traverse (quoteSharedValue st depth) mType
        canReach <-
            if castsAreErased (closureEnv clos)
                then do
                    mTypeReach <- maybe (pure False) (fmap fst . valueCanReachIO (rqMemo st)) mType
                    if mTypeReach
                        then pure True
                        else fst <$> closureCanReachIO (rqMemo st) clos
                else pure False
        (param', bodyFree, bodyBlocked, buildBody) <-
            if castsAreErased (closureEnv clos) && canReach
                then quoteRuntimeClosureShared st depth clos
                else pure (quoteBinder (if castsAreErased (closureEnv clos) then NoAccessFix else CheckAccessFix) depth param clos)
        let typeFree = maybe Set.empty qrFreeVars mTypeRes
            typeBlocked = maybe Map.empty qrBlocked mTypeRes
        pure $
            QuoteResult
                (Set.union typeFree bodyFree)
                (Map.unionWith Set.union typeBlocked bodyBlocked)
                (\lvlMap -> Lambda vis param' (fmap (\r -> qrBuild r lvlMap) mTypeRes) (buildBody lvlMap))
    VCon con args -> do
        quotedArgs <- traverse (\(vis, a) -> (,) vis <$> quoteSharedValue st depth a) args
        pure (foldl (\acc (vis, aRes) -> combineQR (Application vis) acc aRes) (pureQR (Variable con)) quotedArgs)
    VId a x y ->
        foldAppExplicit Identity <$> traverse (quoteSharedValue st depth) [a, x, y]
    VRefl a x ->
        foldAppExplicit Reflexivity <$> traverse (quoteSharedValue st depth) [a, x]
    VPrimJ args ->
        foldAppExplicit J <$> traverse (quoteSharedValue st depth) args
    VPrimAbort args ->
        foldAppExplicit Abort <$> traverse (quoteSharedValue st depth) args
    VPrimQuotient constant args ->
        foldAppExplicit (Quotient constant) <$> traverse (quoteSharedValue st depth) args
    VPrimAccess constant args ->
        foldAppExplicit (Access constant) <$> traverse (quoteSharedValue st depth) args
    VPrimAccessRun args ->
        foldAppExplicit (Access AccessFix) <$> traverse (quoteSharedValue st depth) args
    VPrimAccessRec carrier relation motive functional args ->
        quoteAccessRecShared st depth carrier relation motive functional args
    VAxiom constant -> pure (pureQR (Axiom constant))
    VPrimIdentity args ->
        foldAppExplicit Identity <$> traverse (quoteSharedValue st depth) args
    VPrimReflexivity args ->
        foldAppExplicit Reflexivity <$> traverse (quoteSharedValue st depth) args
    VPrimOp operation args ->
        foldPrimitive operation <$> traverse (quoteSharedValue st depth) args
    VLit lit -> pure (pureQR (Literal lit))
    VPrimType pt -> pure (pureQR (PrimType pt))
    VVoidType -> pure (pureQR VoidType)
    VNeutral neu -> quoteRuntimeNeutral st depth neu
    VGlued neu unfolded
        | isRuntimeLocal neu || isLocalName neu || isBlockedOnEliminator unfolded ->
            quoteRuntimeNeutral st depth neu
        | otherwise ->
            quoteSharedValue st depth unfolded
    VMetaVar _ -> pure (pureQR (Hole Nothing))
    VHole _ -> pure (pureQR (Hole Nothing))

-- | quotes a runtime accessibility callback inside a shared runtime root.
quoteAccessRecShared ::
    RuntimeQuoteState ->
    Int ->
    Value ->
    Value ->
    Value ->
    Value ->
    [Value] ->
    IO QuoteResult
quoteAccessRecShared st depth carrier relation motive functional args = case args of
    [] -> do
        prefix <- traverse (quoteSharedValue st depth) [carrier, relation, motive, functional]
        let prefixRes = foldAppExplicit (Access AccessFix) prefix
            avoid = Set.union (qrFreeVars prefixRes) (Map.foldr Set.union Set.empty (qrBlocked prefixRes))
            yName = freshIdentifier (Identifier "y") avoid
            ryName = freshIdentifier (Identifier "ry") (Set.insert yName avoid)
            bodyRes = foldAppExplicit (Access AccessFix) (prefix ++ [pureQR (Variable yName), pureQR (Hole Nothing)])
            blocked' = Map.map (Set.insert yName . Set.insert ryName) (qrBlocked bodyRes)
        pure $
            QuoteResult
                (qrFreeVars prefixRes)
                blocked'
                (\lvlMap -> Lambda Explicit yName Nothing (Lambda Explicit ryName Nothing (qrBuild bodyRes lvlMap)))
    [point] -> do
        prefix <- traverse (quoteSharedValue st depth) [carrier, relation, motive, functional, point]
        let prefixRes = foldAppExplicit (Access AccessFix) prefix
            avoid = Set.union (qrFreeVars prefixRes) (Map.foldr Set.union Set.empty (qrBlocked prefixRes))
            ryName = freshIdentifier (Identifier "ry") avoid
            bodyRes = foldAppExplicit (Access AccessFix) (prefix ++ [pureQR (Hole Nothing)])
            blocked' = Map.map (Set.insert ryName) (qrBlocked bodyRes)
        pure $
            QuoteResult
                (qrFreeVars prefixRes)
                blocked'
                (\lvlMap -> Lambda Explicit ryName Nothing (qrBuild bodyRes lvlMap))
    _ ->
        foldAppExplicit (Access AccessFix)
            <$> traverse (quoteSharedValue st depth) ([carrier, relation, motive, functional] ++ args)

-- | quotes a runtime closure without evaluating its body, looking up only free non-global captures.
quoteRuntimeClosureShared ::
    RuntimeQuoteState ->
    Int ->
    Closure ->
    IO (Identifier, Set Identifier, Map Int (Set Identifier), Map Int Identifier -> Expression)
quoteRuntimeClosureShared st depth (Closure cParam cBody cEnv) = do
    let bodyFree = Set.delete cParam (expressionMentions cBody)
        localEntries =
            [ (name, value)
            | name <- Set.toList bodyFree
            , not (isGlobalBinding name cEnv)
            , Just value <- [environmentLookup name cEnv]
            , not (isSelfBinding name value)
            ]
    needed <- traverse (\(name, value) -> (,) name <$> quoteSharedValue st depth value) localEntries
    let allNeededFree = Set.unions (map (qrFreeVars . snd) needed)
        allNeededLevelKeys = Map.keysSet (Map.unions (map (qrBlocked . snd) needed))
        baseAvoid = Set.unions [freeVariables cBody, allBindersExpr cBody, allNeededFree, Set.fromList (map fst needed)]
        (_, lvlPhMap) =
            Set.foldl'
                ( \(used, acc) lvl ->
                    let ph = freshIdentifier (Identifier ("_lvl" <> Text.pack (show lvl))) used
                     in (Set.insert ph used, Map.insert lvl ph acc)
                )
                (baseAvoid, Map.empty)
                allNeededLevelKeys
        neededExprs = [(name, qrBuild valRes lvlPhMap) | (name, valRes) <- needed]
        replacementFree = Set.unions [freeVariables expr | (_, expr) <- neededExprs]
        cParam' = if Set.member cParam replacementFree then freshIdentifier cParam (Set.union baseAvoid (Set.fromList (Map.elems lvlPhMap))) else cParam
        renamedBody =
            if cParam' /= cParam
                then substitute cParam (Variable cParam') cBody
                else cBody
        closedBody = substituteAll (Map.fromList neededExprs) renamedBody
        closedFree = Set.delete cParam' (freeVariables closedBody)
        lvlPhSet = Set.fromList (Map.elems lvlPhMap)
        actualFree = Set.difference closedFree lvlPhSet
        activeLevels = Set.fromList [lvl | (lvl, ph) <- Map.toList lvlPhMap, Set.member ph closedFree]
        closedBinders = Set.insert cParam' (allBindersExpr closedBody)
        neededBlocked = Map.fromSet (const closedBinders) activeLevels
        buildBody lvlMap =
            let phToFinal = Map.fromList [(ph, Map.findWithDefault ph lvl lvlMap) | (lvl, ph) <- Map.toList lvlPhMap]
             in if Map.null phToFinal
                    then closedBody
                    else replaceExprVars phToFinal closedBody
    pure (cParam', actualFree, neededBlocked, buildBody)

-- | quotes a neutral term inside a shared runtime root.
quoteRuntimeNeutral :: RuntimeQuoteState -> Int -> Neutral -> IO QuoteResult
quoteRuntimeNeutral st depth neutralTerm = case neutralTerm of
    NVar x -> pure (QuoteResult (Set.singleton x) Map.empty (const (Variable x)))
    NLevel lvl ->
        pure $
            QuoteResult
                Set.empty
                (Map.singleton lvl Set.empty)
                (\lvlMap -> Variable (Map.findWithDefault (Identifier ("_l" <> Text.pack (show lvl))) lvl lvlMap))
    NMetaVar i -> pure (pureQR (MetaVar i))
    NHole _ -> pure (pureQR (Hole Nothing))
    NApp neu vis arg ->
        combineQR (Application vis) <$> quoteRuntimeNeutral st depth neu <*> quoteSharedValue st depth arg
    NCase target branches env -> do
        let printedTarget = case target of
                NStuck (VGlued neu _) -> neu
                _ -> target
        targetRes <- quoteRuntimeNeutral st depth printedTarget
        let shell = Case (Hole Nothing) Nothing branches
            branchVars = freeVariables shell
            binders = Set.fromList (concatMap branchBinders branches)
            entries =
                [ (name, value)
                | name <- Set.toList branchVars
                , Just value <- [environmentLookup name env]
                , not (isSelfBinding name value)
                , not (isRecursiveDefinition name value)
                ]
        needed <- traverse (\(name, value) -> (,) name <$> quoteSharedValue st depth value) entries
        pure (assembleCaseResult targetRes shell branches branchVars binders needed)
    NJ a x p d y prf -> do
        argsRes <- traverse (quoteSharedValue st depth) [a, x, p, d, y]
        prfRes <- quoteRuntimeNeutral st depth prf
        pure (foldAppExplicit J (argsRes ++ [prfRes]))
    NQuotLift carrier relation target function respect quotient -> do
        argsRes <- traverse (quoteSharedValue st depth) [carrier, relation, target, function, respect]
        quotRes <- quoteRuntimeNeutral st depth quotient
        pure (foldAppExplicit (Quotient QuotientLift) (argsRes ++ [quotRes]))
    NAccessFix a r c f x h ->
        foldAppExplicit (Access AccessFix) <$> traverse (quoteSharedValue st depth) [a, r, c, f, x, h]
    NAbort ty v ->
        combineQR (Application Explicit)
            <$> (mapQR (Application Explicit Abort) <$> quoteSharedValue st depth ty)
            <*> quoteRuntimeNeutral st depth v
    NStuck v -> quoteSharedValue st depth v
    NPrimOp operation args ->
        foldPrimitive operation <$> traverse (quoteSharedValue st depth) args
    NByRun inner ->
        mapQR ByRun <$> quoteSharedValue st depth inner
    NLocal name statements env ->
        quoteRuntimeNeutral st depth (NCase blockTarget (blockBranches name statements) env)

-- | wraps collected shared bindings around a root quote result using clean let names.
wrapSharedLets :: [(Identifier, QuoteResult)] -> QuoteResult -> QuoteResult
wrapSharedLets [] rootRes = rootRes
wrapSharedLets bindings rootRes =
    let allResults = rootRes : map snd bindings
        baseAvoid =
            Set.unions
                ( Set.fromList (map fst bindings)
                    : [ Set.unions
                            ( qrFreeVars res
                                : allBindersExpr (qrBuild res Map.empty)
                                : Map.elems (qrBlocked res)
                            )
                      | res <- allResults
                      ]
                )
        (_, phToClean) =
            foldl'
                ( \(used, acc) (ph, _) ->
                    let clean = freshIdentifier (Identifier "_s") used
                     in (Set.insert clean used, Map.insert ph clean acc)
                )
                (baseAvoid, Map.empty)
                bindings
        renameRes res =
            res
                { qrFreeVars = Set.map (\v -> Map.findWithDefault v v phToClean) (qrFreeVars res)
                , qrBlocked = Map.map (Set.map (\v -> Map.findWithDefault v v phToClean)) (qrBlocked res)
                , qrBuild = \lvlMap -> replaceExprVars phToClean (qrBuild res lvlMap)
                }
        wrapOne (ph, defRes) bodyRes =
            let name = Map.findWithDefault ph ph phToClean
                defRes' = renameRes defRes
                freeVars' = Set.union (qrFreeVars defRes') (Set.delete name (qrFreeVars bodyRes))
                blocked' = Map.unionWith Set.union (qrBlocked defRes') (Map.map (Set.insert name) (qrBlocked bodyRes))
             in QuoteResult
                    freeVars'
                    blocked'
                    (\lvlMap -> Let name Nothing (qrBuild defRes' lvlMap) (qrBuild bodyRes lvlMap))
     in foldr wrapOne (renameRes rootRes) bindings

-- | counts free runtime variable occurrences in an expression for share detection.
exprVarCounts :: Expression -> Map Identifier Int
exprVarCounts expr = case expr of
    Variable name -> Map.singleton name 1
    ByRun inner -> exprVarCounts inner
    Located _ inner -> exprVarCounts inner
    Projection term field -> Map.insertWith (+) field 1 (exprVarCounts term)
    RecordLiteral name fields ->
        Map.unionsWith
            (+)
            ( Map.singleton (Identifier ("mk" <> unIdentifier name)) 1
                : Map.singleton name 1
                : map (exprVarCounts . snd) fields
            )
    Tuple elems -> Map.unionsWith (+) (map exprVarCounts elems)
    Case target mMotive branches ->
        let targetCounts = exprVarCounts target
            motiveCounts = maybe Map.empty (\(mv, mt) -> Map.delete mv (exprVarCounts mt)) mMotive
         in Map.unionsWith (+) (targetCounts : motiveCounts : map branchVarCounts branches)
    Let param mType defExpr body ->
        Map.unionsWith
            (+)
            [ maybe Map.empty exprVarCounts mType
            , exprVarCounts defExpr
            , Map.delete param (exprVarCounts body)
            ]
    Lambda _ param mType body ->
        Map.unionWith
            (+)
            (maybe Map.empty exprVarCounts mType)
            (Map.delete param (exprVarCounts body))
    Application _ fn arg ->
        Map.unionWith (+) (exprVarCounts fn) (exprVarCounts arg)
    Pi _ param dom codom ->
        Map.unionWith (+) (exprVarCounts dom) (Map.delete param (exprVarCounts codom))
    Annotation term ty ->
        Map.unionWith (+) (exprVarCounts term) (exprVarCounts ty)
    _ -> Map.empty

-- | counts free runtime variable occurrences inside a case branch.
branchVarCounts :: CaseBranch -> Map Identifier Int
branchVarCounts (CaseBranch pat rhss wheres) =
    let localNames = concatMap statementBindings wheres
        counts = Map.unionsWith (+) (map rhsVarCounts rhss ++ map stmtVarCounts wheres)
     in foldr Map.delete counts (patternBindings pat ++ localNames)

-- | counts free runtime variable occurrences inside a guarded right-hand side.
rhsVarCounts :: GuardedRhs -> Map Identifier Int
rhsVarCounts (GuardedRhs guards body) = go guards
  where
    go [] = exprVarCounts body
    go (BoolGuard cond : gs) = Map.unionWith (+) (exprVarCounts cond) (go gs)
    go (PatGuard pat gExpr : gs) =
        Map.unionWith (+) (exprVarCounts gExpr) (foldr Map.delete (go gs) (patternBindings pat))

-- | counts free runtime variable occurrences inside a statement.
stmtVarCounts :: Statement -> Map Identifier Int
stmtVarCounts stmt = case stmt of
    TypeSignature _ ty -> exprVarCounts ty
    Definition _ _ mType expr ->
        Map.unionWith (+) (maybe Map.empty exprVarCounts mType) (exprVarCounts expr)
    FunctionDefinition _ _ mType clauses ->
        Map.unionsWith (+) (maybe Map.empty exprVarCounts mType : map clauseVarCounts clauses)
    FunctionClause clause -> clauseVarCounts clause
    Evaluation expr -> exprVarCounts expr
    _ -> Map.empty

-- | counts free runtime variable occurrences inside a function clause.
clauseVarCounts :: Clause -> Map Identifier Int
clauseVarCounts (Clause _ pats rhss wheres) =
    let counts = Map.unionsWith (+) (map rhsVarCounts rhss ++ map stmtVarCounts wheres)
     in foldr Map.delete counts (concatMap patternBindings pats ++ concatMap statementBindings wheres)

-- | quotes case branches while closing over variables from the environment.
quoteNeutralCase :: Int -> Neutral -> [CaseBranch] -> Environment -> QuoteResult
quoteNeutralCase = quoteNeutralCaseWith CheckAccessFix

-- | quotes case branches under a quotation mode, looking up only free branch names.
quoteNeutralCaseWith :: QuoteMode -> Int -> Neutral -> [CaseBranch] -> Environment -> QuoteResult
quoteNeutralCaseWith mode depth target branches env =
    let targetRes = quoteNeutralResWith mode depth target
        shell = Case (Hole Nothing) Nothing branches
        branchVars = freeVariables shell
        binders = Set.fromList (concatMap branchBinders branches)
        needed =
            [ (name, quoteAtWith mode depth value)
            | name <- Set.toList branchVars
            , Just value <- [environmentLookup name env]
            , not (isSelfBinding name value)
            , not (isRecursiveDefinition name value)
            ]
     in assembleCaseResult targetRes shell branches branchVars binders needed

-- | assembles a quoted case expression from its quoted scrutinee and captured branch values.
assembleCaseResult ::
    QuoteResult ->
    Expression ->
    [CaseBranch] ->
    Set Identifier ->
    Set Identifier ->
    [(Identifier, QuoteResult)] ->
    QuoteResult
assembleCaseResult targetRes shell branches branchVars binders needed =
    let allNeededFree = Set.unions (map (qrFreeVars . snd) needed)
        allNeededLevelKeys = Map.keysSet (Map.unions (map (qrBlocked . snd) needed))
        baseAvoid = Set.unions [branchVars, binders, allNeededFree]
        (_, lvlPhMap) =
            Set.foldl'
                ( \(used, acc) lvl ->
                    let ph = freshIdentifier (Identifier ("_lvl" <> Text.pack (show lvl))) used
                     in (Set.insert ph used, Map.insert lvl ph acc)
                )
                (baseAvoid, Map.empty)
                allNeededLevelKeys
        neededExprs = [(name, qrBuild valRes lvlPhMap) | (name, valRes) <- needed]
        closed = substituteAll (Map.fromList neededExprs) shell
        closedBranches = case closed of
            Case _ _ bs -> bs
            _ -> branches
        closedFree = freeVariables (Case (Hole Nothing) Nothing closedBranches)
        lvlPhSet = Set.fromList (Map.elems lvlPhMap)
        actualFree = Set.difference closedFree lvlPhSet
        activeLevels = Set.fromList [lvl | (lvl, ph) <- Map.toList lvlPhMap, Set.member ph closedFree]
        closedBinders = allBindersExpr closed
        neededBlocked = Map.fromSet (const closedBinders) activeLevels
        buildCase lvlMap =
            let phToFinal = Map.fromList [(ph, Map.findWithDefault ph lvl lvlMap) | (lvl, ph) <- Map.toList lvlPhMap]
                branchesFinal =
                    if Map.null phToFinal
                        then closedBranches
                        else map (replaceBranchVars phToFinal) closedBranches
             in Case (qrBuild targetRes lvlMap) Nothing branchesFinal
     in QuoteResult
            (Set.union (qrFreeVars targetRes) actualFree)
            (Map.unionWith Set.union (qrBlocked targetRes) neededBlocked)
            buildCase

-- | collects every binder spelling occurring in an expression.
allBindersExpr :: Expression -> Set Identifier
allBindersExpr expr = case expr of
    Lambda _ param mType body ->
        Set.insert param (maybe Set.empty allBindersExpr mType <> allBindersExpr body)
    Pi _ param dom codom ->
        Set.insert param (allBindersExpr dom <> allBindersExpr codom)
    Let param mType defExpr body ->
        Set.insert param (maybe Set.empty allBindersExpr mType <> allBindersExpr defExpr <> allBindersExpr body)
    Application _ fn arg ->
        allBindersExpr fn <> allBindersExpr arg
    Annotation term ty ->
        allBindersExpr term <> allBindersExpr ty
    Case target mMotive branches ->
        allBindersExpr target
            <> maybe Set.empty (\(mv, mt) -> Set.insert mv (allBindersExpr mt)) mMotive
            <> Set.unions (map allBindersBranch branches)
    Located _ inner -> allBindersExpr inner
    ByRun inner -> allBindersExpr inner
    Projection term _ -> allBindersExpr term
    RecordLiteral _ fields -> Set.unions (map (allBindersExpr . snd) fields)
    Tuple elems -> Set.unions (map allBindersExpr elems)
    _ -> Set.empty

-- | collects pattern, guard, and local binders from a branch.
allBindersBranch :: CaseBranch -> Set Identifier
allBindersBranch (CaseBranch pat rhss wheres) =
    Set.fromList (patternBindings pat)
        <> Set.unions (map allBindersRhs rhss)
        <> Set.fromList (concatMap statementBindings wheres)
        <> Set.unions (map allBindersStmt wheres)

-- | collects binders introduced by guards and the guarded body.
allBindersRhs :: GuardedRhs -> Set Identifier
allBindersRhs (GuardedRhs guards body) =
    Set.unions (map allBindersGuard guards) <> allBindersExpr body
  where
    allBindersGuard (BoolGuard cond) = allBindersExpr cond
    allBindersGuard (PatGuard pat gExpr) = Set.fromList (patternBindings pat) <> allBindersExpr gExpr

-- | collects names bound by a local statement.
allBindersStmt :: Statement -> Set Identifier
allBindersStmt stmt = case stmt of
    Definition _ name mType expr ->
        Set.insert name (maybe Set.empty allBindersExpr mType <> allBindersExpr expr)
    FunctionDefinition _ name mType clauses ->
        Set.insert name (maybe Set.empty allBindersExpr mType <> Set.unions (map allBindersClause clauses))
    FunctionClause clause -> allBindersClause clause
    _ -> Set.empty

-- | collects pattern and local binders from a clause.
allBindersClause :: Clause -> Set Identifier
allBindersClause (Clause _ pats rhss wheres) =
    Set.fromList (concatMap patternBindings pats)
        <> Set.unions (map allBindersRhs rhss)
        <> Set.fromList (concatMap statementBindings wheres)
        <> Set.unions (map allBindersStmt wheres)

-- | renames bound references in a branch without changing its patterns.
replaceBranchVars :: Map Identifier Identifier -> CaseBranch -> CaseBranch
replaceBranchVars renames (CaseBranch pat rhss wheres) =
    CaseBranch pat (map (replaceRhsVars renames) rhss) (map (replaceStmtVars renames) wheres)

-- | renames references in guarded expressions and their bodies.
replaceRhsVars :: Map Identifier Identifier -> GuardedRhs -> GuardedRhs
replaceRhsVars renames (GuardedRhs guards body) =
    GuardedRhs (map replaceGuardVars guards) (replaceExprVars renames body)
  where
    replaceGuardVars (BoolGuard cond) = BoolGuard (replaceExprVars renames cond)
    replaceGuardVars (PatGuard pat gExpr) = PatGuard pat (replaceExprVars renames gExpr)

-- | renames references in local statement expressions.
replaceStmtVars :: Map Identifier Identifier -> Statement -> Statement
replaceStmtVars renames stmt = case stmt of
    TypeSignature name ty -> TypeSignature name (replaceExprVars renames ty)
    Definition partial name mType expr ->
        Definition partial name (fmap (replaceExprVars renames) mType) (replaceExprVars renames expr)
    FunctionDefinition partial name mType clauses ->
        FunctionDefinition partial name (fmap (replaceExprVars renames) mType) (map replaceClauseVars clauses)
    FunctionClause clause -> FunctionClause (replaceClauseVars clause)
    Evaluation expr -> Evaluation (replaceExprVars renames expr)
    other -> other
  where
    replaceClauseVars (Clause name pats rhss wheres) =
        Clause name pats (map (replaceRhsVars renames) rhss) (map (replaceStmtVars renames) wheres)

-- | renames variable references throughout an expression tree.
replaceExprVars :: Map Identifier Identifier -> Expression -> Expression
replaceExprVars renames expr = case expr of
    Variable name -> Variable (Map.findWithDefault name name renames)
    Lambda vis param mType body ->
        Lambda vis param (fmap (replaceExprVars renames) mType) (replaceExprVars renames body)
    Pi vis param dom codom ->
        Pi vis param (replaceExprVars renames dom) (replaceExprVars renames codom)
    Let param mType defExpr body ->
        Let param (fmap (replaceExprVars renames) mType) (replaceExprVars renames defExpr) (replaceExprVars renames body)
    Application vis fn arg ->
        Application vis (replaceExprVars renames fn) (replaceExprVars renames arg)
    Annotation term ty ->
        Annotation (replaceExprVars renames term) (replaceExprVars renames ty)
    Case target mMotive branches ->
        Case
            (replaceExprVars renames target)
            (fmap (\(mv, mt) -> (mv, replaceExprVars renames mt)) mMotive)
            (map (replaceBranchVars renames) branches)
    Located sp inner -> Located sp (replaceExprVars renames inner)
    ByRun inner -> ByRun (replaceExprVars renames inner)
    Projection term field -> Projection (replaceExprVars renames term) field
    RecordLiteral name fields -> RecordLiteral name [(f, replaceExprVars renames e) | (f, e) <- fields]
    Tuple elems -> Tuple (map (replaceExprVars renames) elems)
    other -> other

-- | detects values blocked on a neutral eliminator.
isBlockedOnEliminator :: Value -> Bool
isBlockedOnEliminator val = case unwrapGlued val of
    VNeutral neu -> isEliminatorNeutral neu
    VPrimOp operation args -> length args == primitiveArity operation
    _ -> False

-- | identifies neutral terms that represent eliminators.
isEliminatorNeutral :: Neutral -> Bool
isEliminatorNeutral neu = case neu of
    NCase{} -> True
    NJ{} -> True
    NQuotLift{} -> True
    NAccessFix{} -> True
    NAbort{} -> True
    NPrimOp{} -> True
    NApp fn _ _ -> isEliminatorNeutral fn
    NStuck inner -> isBlockedOnEliminator inner
    NLocal{} -> True
    _ -> False

-- | detects an environment binding that evaluates back to its own variable.
isSelfBinding :: Identifier -> Value -> Bool
isSelfBinding name value = case value of
    VNeutral (NVar other) -> other == name
    _ -> False

{- | detects a definition whose name stays when a term is written out, since its body mentions it again.
only a definition of the module may stay a name, because it captured nothing. a run has no folded
values, so there every definition that calls itself stays a name, and a run compares nothing.
-}
isRecursiveDefinition :: Identifier -> Value -> Bool
isRecursiveDefinition name value = case value of
    VGlued (NVar other) unfolded -> other == name && callsItself name unfolded
    VGlued (NLocal other _ env) unfolded | castsAreErased env -> other == name && callsItself name unfolded
    VLambda _ _ _ closure -> castsAreErased (closureEnv closure) && isGlobalBinding name (closureEnv closure) && callsItself name value
    _ -> False

-- | tells whether the environment of a function gives its name the same function.
callsItself :: Identifier -> Value -> Bool
callsItself name value = case unwrapGlued value of
    VLambda _ param _ (Closure closureParameter body closureEnvironment) ->
        case fmap unwrapGlued (environmentLookup name closureEnvironment) of
            Just (VLambda _ param' _ (Closure closureParameter' body' _)) ->
                param == param' && closureParameter == closureParameter' && body == body'
            _ -> False
    _ -> False

-- | lists names introduced by a branch pattern.
branchBinders :: CaseBranch -> [Identifier]
branchBinders (CaseBranch pat rhss wheres) =
    patternBindings pat
        ++ concat [patternBindings guardPattern | GuardedRhs guards _ <- rhss, PatGuard guardPattern _ <- guards]
        ++ concatMap statementBindings wheres

{- | evaluates an expression to weak head normal form without reducing under
binders or forcing nested glued thunks.
-}
evaluateWeakHeadNormalForm :: Environment -> Expression -> Expression
evaluateWeakHeadNormalForm env expr =
    resolveExpression (quoteWeakHeadTop env (evaluate env expr))

-- | quotes a top-level value while unfolding only when it is not stuck.
quoteWeakHeadTop :: Environment -> Value -> Expression
quoteWeakHeadTop outerEnv val = case val of
    VGlued neu unfolded ->
        if isBlockedOnEliminator unfolded
            then quoteWeakHeadNeutral outerEnv neu
            else quoteWeakHeadTop outerEnv unfolded
    _ -> quoteWeakHeadSub outerEnv val

-- | quotes a subvalue without reducing beneath its binders.
quoteWeakHeadSub :: Environment -> Value -> Expression
quoteWeakHeadSub outerEnv val = case val of
    VUniverse lvl -> Universe lvl
    VPi vis param dom clos ->
        let (param', body) = quoteWeakHeadClosure outerEnv param clos
         in Pi vis param' (quoteWeakHeadSub outerEnv dom) body
    VLambda vis param mType clos ->
        let (param', body) = quoteWeakHeadClosure outerEnv param clos
         in Lambda vis param' (fmap (quoteWeakHeadSub outerEnv) mType) body
    VCon con args ->
        foldl (\acc (vis, a) -> Application vis acc (quoteWeakHeadSub outerEnv a)) (Variable con) args
    VId a x y ->
        foldl (Application Explicit) Identity (map (quoteWeakHeadSub outerEnv) [a, x, y])
    VRefl a x ->
        foldl (Application Explicit) Reflexivity (map (quoteWeakHeadSub outerEnv) [a, x])
    VPrimJ args ->
        foldl (Application Explicit) J (map (quoteWeakHeadSub outerEnv) args)
    VPrimAbort args ->
        foldl (Application Explicit) Abort (map (quoteWeakHeadSub outerEnv) args)
    VPrimQuotient constant args ->
        foldl (Application Explicit) (Quotient constant) (map (quoteWeakHeadSub outerEnv) args)
    VPrimAccess constant args ->
        foldl (Application Explicit) (Access constant) (map (quoteWeakHeadSub outerEnv) args)
    VPrimAccessRun args ->
        foldl (Application Explicit) (Access AccessFix) (map (quoteWeakHeadSub outerEnv) args)
    VPrimAccessRec carrier relation motive functional args ->
        let prefix = map (quoteWeakHeadSub outerEnv) [carrier, relation, motive, functional]
         in case args of
                [] ->
                    let avoid = Set.unions (map freeVariables prefix)
                        yName = freshIdentifier (Identifier "y") avoid
                        ryName = freshIdentifier (Identifier "ry") (Set.insert yName avoid)
                        body = foldl (Application Explicit) (Access AccessFix) (prefix ++ [Variable yName, Hole Nothing])
                     in Lambda Explicit yName Nothing (Lambda Explicit ryName Nothing body)
                [point] ->
                    let pointExpr = quoteWeakHeadSub outerEnv point
                        avoid = Set.unions (map freeVariables (prefix ++ [pointExpr]))
                        ryName = freshIdentifier (Identifier "ry") avoid
                        body = foldl (Application Explicit) (Access AccessFix) (prefix ++ [pointExpr, Hole Nothing])
                     in Lambda Explicit ryName Nothing body
                _ ->
                    foldl (Application Explicit) (Access AccessFix) (prefix ++ map (quoteWeakHeadSub outerEnv) args)
    VAxiom constant -> Axiom constant
    VPrimIdentity args ->
        foldl (Application Explicit) Identity (map (quoteWeakHeadSub outerEnv) args)
    VPrimReflexivity args ->
        foldl (Application Explicit) Reflexivity (map (quoteWeakHeadSub outerEnv) args)
    VPrimOp operation args ->
        foldl (\function (visibility, argument) -> Application visibility function (quoteWeakHeadSub outerEnv argument)) (PrimOp operation) (zip (primitiveVisibilities operation) args)
    VLit lit -> Literal lit
    VPrimType pt -> PrimType pt
    VVoidType -> VoidType
    VNeutral neu -> quoteWeakHeadNeutral outerEnv neu
    VGlued neu _ -> quoteWeakHeadNeutral outerEnv neu
    VMetaVar _ -> Hole Nothing
    VHole _ -> Hole Nothing

-- | quotes a closure while substituting only captured values used by its body.
quoteWeakHeadClosure :: Environment -> Identifier -> Closure -> (Identifier, Expression)
quoteWeakHeadClosure outerEnv _param (Closure cParam cBody cEnv) =
    let bodyFree = Set.delete cParam (freeVariables cBody)
        needed =
            [ (name, quoteWeakHeadSub outerEnv value)
            | name <- Set.toList bodyFree
            , Just value <- [environmentLookup name cEnv]
            , not (isSelfBinding name value)
            , not (isWeakHeadRecursive name value)
            ]
        replacementFree = Set.unions (map (freeVariables . snd) needed)
        avoid = Set.unions [replacementFree, freeVariables cBody, allBindersExpr cBody, Set.fromList (map fst needed)]
        cParam' = if Set.member cParam replacementFree then freshIdentifier cParam avoid else cParam
        renamedBody =
            if cParam' /= cParam
                then substitute cParam (Variable cParam') cBody
                else cBody
     in (cParam', substituteAll (Map.fromList needed) renamedBody)

-- | detects a recursive closure that must remain an external reference.
isWeakHeadRecursive :: Identifier -> Value -> Bool
isWeakHeadRecursive name value = case value of
    VGlued (NVar other) _ -> other == name
    VLambda _ _ _ closure -> castsAreErased (closureEnv closure) && callsItself name value
    _ -> False

-- | quotes a neutral value and closes over required case-branch variables.
quoteWeakHeadNeutral :: Environment -> Neutral -> Expression
quoteWeakHeadNeutral outerEnv neutralTerm = case neutralTerm of
    NVar x -> Variable x
    NLevel lvl -> Variable (Identifier ("_l" <> Text.pack (show lvl)))
    NMetaVar i -> MetaVar i
    NHole _ -> Hole Nothing
    NApp neu vis arg ->
        Application vis (quoteWeakHeadNeutral outerEnv neu) (quoteWeakHeadSub outerEnv arg)
    NCase target branches env ->
        let shell = Case (Hole Nothing) Nothing branches
            branchVars = freeVariables shell
            needed =
                [ (name, quoteWeakHeadSub outerEnv value)
                | name <- Set.toList branchVars
                , Just value <- [environmentLookup name env]
                , not (isSelfBinding name value)
                , not (isWeakHeadRecursive name value)
                ]
         in case substituteAll (Map.fromList needed) shell of
                Case _ ann branches' -> Case (quoteWeakHeadNeutral outerEnv target) ann branches'
                other -> other
    NJ a x p d y prf ->
        foldl
            (Application Explicit)
            J
            [ quoteWeakHeadSub outerEnv a
            , quoteWeakHeadSub outerEnv x
            , quoteWeakHeadSub outerEnv p
            , quoteWeakHeadSub outerEnv d
            , quoteWeakHeadSub outerEnv y
            , quoteWeakHeadNeutral outerEnv prf
            ]
    NQuotLift carrier relation target function respect quotient ->
        foldl
            (Application Explicit)
            (Quotient QuotientLift)
            [ quoteWeakHeadSub outerEnv carrier
            , quoteWeakHeadSub outerEnv relation
            , quoteWeakHeadSub outerEnv target
            , quoteWeakHeadSub outerEnv function
            , quoteWeakHeadSub outerEnv respect
            , quoteWeakHeadNeutral outerEnv quotient
            ]
    NAccessFix a r c f x h ->
        foldl (Application Explicit) (Access AccessFix) (map (quoteWeakHeadSub outerEnv) [a, r, c, f, x, h])
    NAbort ty v ->
        Application Explicit (Application Explicit Abort (quoteWeakHeadSub outerEnv ty)) (quoteWeakHeadNeutral outerEnv v)
    NStuck v -> quoteWeakHeadSub outerEnv v
    NPrimOp operation args ->
        foldl (\function (visibility, argument) -> Application visibility function (quoteWeakHeadSub outerEnv argument)) (PrimOp operation) (zip (primitiveVisibilities operation) args)
    NByRun inner ->
        ByRun (quoteWeakHeadSub outerEnv inner)
    NLocal name statements env ->
        quoteWeakHeadNeutral outerEnv (NCase blockTarget (blockBranches name statements) env)

-- | fully normalizes an expression by evaluating under binders.
normalize :: Environment -> Expression -> Expression
normalize env expr =
    quote (environmentNames env `Set.union` freeVariables expr) (evaluate env expr)
