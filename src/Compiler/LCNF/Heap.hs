-- | A pure reference-counting heap simulator for counted, closed LCNF. It
-- executes the inserted @inc@, @dec@, @reset@ and @reuse@ operations against a
-- model of the runtime heap, independently of the C runtime, and reports the
-- allocation, free and reuse counts. Anything whose ownership is not modelled
-- (closures, partial applications, effects, boxed literals) is rejected.
module Compiler.LCNF.Heap
    ( HeapOptions (..)
    , defaultHeapOptions
    , HeapStats (..)
    , HeapResult (..)
    , HeapError (..)
    , HeapFeature (..)
    , simulateHeap
    ) where

import AST (Identifier, Literal (..))
import Compiler.LCNF
import Compiler.LCNF.Eval (CValue (..))
import Compiler.LCNF.RC (RCLintError, lintRC)
import Compiler.LIR (LConTag (..), LModule (..), LPrimOp (..))
import Compiler.LIR.Eval (EvalError, LValue (LValCon, LValErased, LValLit), applyPrimitive)
import Control.Monad (unless, when)
import Control.Monad.State.Strict (StateT, get, gets, lift, modify', put, runStateT)
import qualified Data.Map.Strict as Map
import Data.Map.Strict (Map)

data HeapOptions = HeapOptions
    { heapStepLimit :: !Int
    , heapForceShared :: !Bool
    }
    deriving (Eq, Show)

defaultHeapOptions :: HeapOptions
defaultHeapOptions = HeapOptions 1000000 False

data HeapStats = HeapStats
    { heapAllocations :: !Int
    , heapFrees :: !Int
    , heapReuseHits :: !Int
    , heapReuseMisses :: !Int
    , heapPeakLiveObjects :: !Int
    , heapSteps :: !Int
    }
    deriving (Eq, Show)

data HeapResult = HeapResult
    { heapValue :: !CValue
    , heapStats :: !HeapStats
    }
    deriving (Eq, Show)

-- | Features whose ownership the simulator does not model.
data HeapFeature
    = FeatureLetRec
    | FeatureClosure
    | FeaturePartialApplication
    | FeatureApplication
    | FeatureGlobalValue !Identifier
    | FeatureLiteral !Literal
    | FeatureEffect !LPrimOp
    | FeatureHeapPrimitive !LPrimOp
    | FeatureInput
    deriving (Eq, Show)

data HeapError
    = HeapInvalidModule ![RCLintError]
    | HeapInvalidStepLimit !Int
    | HeapUnknownDeclaration !Identifier
    | HeapUnknownVariable !VarId
    | HeapUnknownJoin !JoinId
    | HeapArityMismatch !Identifier !Int !Int
    | HeapJoinArityMismatch !JoinId !Int !Int
    | HeapConstructorArity !CtorTag !Int
    | HeapStepLimitExceeded !Int
    | HeapUnsupported !HeapFeature
    | HeapInvalidProjection !VarId !Int
    | HeapNoMatchingAlternative
    | HeapUnreachable
    | HeapDeadObject !Int
    | HeapInvalidCount !VarId
    | HeapBadReuseToken
    | HeapReuseCapacity !Int !Int
    | HeapPrimitiveFailure !LPrimOp !EvalError
    | HeapLeak ![Int]
    deriving (Eq, Show)

-- | Runtime values: immediates, pointers to live constructors, and reset tokens.
data HVal
    = HLit !Literal
    | HNullary !CtorTag
    | HErased
    | HPtr !Int
    | HToken !Int
    | HNullToken
    deriving (Eq, Show)

data Object = Object
    { objRc :: !Int
    , objTag :: !CtorTag
    , objCapacity :: !Int
    , objFields :: ![HVal]
    , objReset :: !Bool
    }

data HeapState = HeapState
    { hsObjects :: !(Map Int Object)
    , hsNext :: !Int
    , hsStats :: !HeapStats
    , hsOptions :: !HeapOptions
    }

type Sim = StateT HeapState (Either HeapError)

type Env = Map VarId HVal

data JoinDef = JoinDef Env [Param] Code (Map JoinId JoinDef)

data Frame = Frame
    { frameEnv :: !Env
    , frameJoins :: !(Map JoinId JoinDef)
    }

failWith :: HeapError -> Sim a
failWith = lift . Left

simulateHeap :: HeapOptions -> CModule -> Identifier -> [CValue] -> Either HeapError HeapResult
simulateHeap options cmodule entry arguments = do
    when (heapStepLimit options <= 0) (Left (HeapInvalidStepLimit (heapStepLimit options)))
    either (Left . HeapInvalidModule) Right (lintRC cmodule)
    let start = HeapState Map.empty 1 (HeapStats 0 0 0 0 0 0) options
    (value, final) <- runStateT (run cmodule entry arguments) start
    pure (HeapResult value (hsStats final))

run :: CModule -> Identifier -> [CValue] -> Sim CValue
run cmodule entry arguments = do
    declaration <- maybe (failWith (HeapUnknownDeclaration entry)) pure (Map.lookup entry (cmoduleDeclarations cmodule))
    let params = funParams declaration
    when (length params /= length arguments) (failWith (HeapArityMismatch entry (length params) (length arguments)))
    roots <- mapM (importValue cmodule) arguments
    result <- callWith cmodule declaration roots
    decoded <- exportValue result
    -- The caller's references to borrowed arguments are released after the call.
    sequence_ [release root | (param, root) <- zip params roots, borrowedParam param]
    release result
    objects <- gets hsObjects
    unless (Map.null objects) (failWith (HeapLeak (Map.keys objects)))
    pure decoded

borrowedParam :: Param -> Bool
borrowedParam param = paramRep param /= RBoxed || paramBorrowed param

-- ---- bookkeeping ----

tick :: Sim ()
tick = do
    state <- get
    let stats = hsStats state
        steps = heapSteps stats + 1
    when (steps > heapStepLimit (hsOptions state)) (failWith (HeapStepLimitExceeded (heapStepLimit (hsOptions state))))
    put state{hsStats = stats{heapSteps = steps}}

allocate :: CtorTag -> [HVal] -> Sim HVal
allocate tag fields = do
    state <- get
    let identifier = hsNext state
        objects = Map.insert identifier (Object 1 tag (length fields) fields False) (hsObjects state)
        stats = hsStats state
        stats' = stats{heapAllocations = heapAllocations stats + 1, heapPeakLiveObjects = max (heapPeakLiveObjects stats) (Map.size objects)}
    put state{hsObjects = objects, hsNext = identifier + 1, hsStats = stats'}
    pure (HPtr identifier)

liveObject :: Int -> Sim Object
liveObject identifier = do
    objects <- gets hsObjects
    maybe (failWith (HeapDeadObject identifier)) pure (Map.lookup identifier objects)

store :: Int -> Object -> Sim ()
store identifier object = modify' (\state -> state{hsObjects = Map.insert identifier object (hsObjects state)})

free :: Int -> Sim ()
free identifier = modify' (\state -> state{hsObjects = Map.delete identifier (hsObjects state), hsStats = (hsStats state){heapFrees = heapFrees (hsStats state) + 1}})

retain :: HVal -> Sim ()
retain value = case value of
    HPtr identifier -> do
        object <- liveObject identifier
        when (objReset object) (failWith (HeapDeadObject identifier))
        store identifier object{objRc = objRc object + 1}
    HToken identifier -> do
        object <- liveObject identifier
        unless (objReset object) (failWith (HeapDeadObject identifier))
        store identifier object{objRc = objRc object + 1}
    _ -> pure ()

release :: HVal -> Sim ()
release value = case value of
    HPtr identifier -> do
        object <- liveObject identifier
        when (objReset object) (failWith (HeapDeadObject identifier))
        if objRc object > 1
            then store identifier object{objRc = objRc object - 1}
            else do
                free identifier
                mapM_ release (objFields object)
    HToken identifier -> do
        object <- liveObject identifier
        unless (objReset object) (failWith (HeapDeadObject identifier))
        if objRc object > 1
            then store identifier object{objRc = objRc object - 1}
            else free identifier
    _ -> pure ()

-- ---- values ----

fixnumRange :: Integer -> Bool
fixnumRange n = n >= -(2 ^ (62 :: Int)) && n <= 2 ^ (62 :: Int) - 1

immediateLiteral :: Literal -> Sim HVal
immediateLiteral literal = case literal of
    LitInt n | fixnumRange n -> pure (HLit literal)
    LitChar _ -> pure (HLit literal)
    _ -> failWith (HeapUnsupported (FeatureLiteral literal))

importValue :: CModule -> CValue -> Sim HVal
importValue cmodule value = case value of
    CValLit literal -> immediateLiteral literal
    CValErased -> pure HErased
    CValCon tag fields
        | length fields /= ctorArity tag -> failWith (HeapConstructorArity tag (length fields))
        | null fields -> pure (HNullary tag)
        | otherwise -> mapM (importValue cmodule) fields >>= allocate tag
    _ -> failWith (HeapUnsupported FeatureInput)

exportValue :: HVal -> Sim CValue
exportValue value = case value of
    HLit literal -> pure (CValLit literal)
    HErased -> pure CValErased
    HNullary tag -> pure (CValCon tag [])
    HPtr identifier -> do
        object <- liveObject identifier
        when (objReset object) (failWith (HeapDeadObject identifier))
        CValCon (objTag object) <$> mapM exportValue (objFields object)
    _ -> failWith (HeapUnsupported FeatureInput)

-- ---- execution ----

callWith :: CModule -> FunDecl -> [HVal] -> Sim HVal
callWith cmodule declaration arguments = do
    let params = funParams declaration
    when (length params /= length arguments) (failWith (HeapArityMismatch (funName declaration) (length params) (length arguments)))
    exec cmodule (Frame (Map.fromList (zip (map paramId params) arguments)) Map.empty) (funBody declaration)

lookupVar :: Frame -> VarId -> Sim HVal
lookupVar frame v = maybe (failWith (HeapUnknownVariable v)) pure (Map.lookup v (frameEnv frame))

evalArg :: CModule -> Frame -> Arg -> Sim HVal
evalArg cmodule frame argument = case argument of
    AVar v -> lookupVar frame v
    AErased -> pure HErased
    ALit literal -> immediateLiteral literal
    AGlobal name -> case Map.lookup name (cmoduleConstructors cmodule) of
        Just tag | ctorArity tag == 0 -> pure (HNullary tag)
        _ -> failWith (HeapUnsupported (FeatureGlobalValue name))

exec :: CModule -> Frame -> Code -> Sim HVal
exec cmodule frame code = tick >> case code of
    CLet param value rest -> do
        result <- evalValue cmodule frame value
        exec cmodule frame{frameEnv = Map.insert (paramId param) result (frameEnv frame)} rest
    CLetRec _ _ -> failWith (HeapUnsupported FeatureLetRec)
    CJoin join params rhs body ->
        let joins = Map.insert join (JoinDef (frameEnv frame) params rhs joins) (frameJoins frame)
         in exec cmodule frame{frameJoins = joins} body
    CJump join arguments -> do
        JoinDef definitionEnv params rhs joins <- maybe (failWith (HeapUnknownJoin join)) pure (Map.lookup join (frameJoins frame))
        when (length params /= length arguments) (failWith (HeapJoinArityMismatch join (length params) (length arguments)))
        values <- mapM (evalArg cmodule frame) arguments
        exec cmodule (Frame (foldr (uncurry Map.insert) definitionEnv (zip (map paramId params) values)) joins) rhs
    CCase scrutinee alternatives -> do
        value <- lookupVar frame scrutinee
        select cmodule frame value alternatives
    CReturn argument -> evalArg cmodule frame argument
    CTailCall target arguments -> do
        declaration <- maybe (failWith (HeapUnknownDeclaration target)) pure (Map.lookup target (cmoduleDeclarations cmodule))
        values <- mapM (evalArg cmodule frame) arguments
        callWith cmodule declaration values
    CInc v rest -> do
        value <- lookupVar frame v
        retain value
        exec cmodule frame rest
    CDec v rest -> do
        value <- lookupVar frame v
        release value
        exec cmodule frame rest
    CUnreachable -> failWith HeapUnreachable

select :: CModule -> Frame -> HVal -> [Alt] -> Sim HVal
select cmodule frame value alternatives = case alternatives of
    [] -> failWith HeapNoMatchingAlternative
    AltDefault body : _ -> exec cmodule frame body
    AltLit literal body : rest
        | value == HLit literal -> exec cmodule frame body
        | otherwise -> select cmodule frame value rest
    AltCtor tag binders body : rest -> case value of
        HNullary actual | actual == tag && null binders -> exec cmodule frame body
        HPtr identifier -> do
            object <- liveObject identifier
            if objReset object
                then failWith (HeapDeadObject identifier)
                else
                    if objTag object == tag && length binders == length (objFields object)
                        then do
                            mapM_ retain (objFields object)
                            exec cmodule frame{frameEnv = foldr (uncurry Map.insert) (frameEnv frame) (zip binders (objFields object))} body
                        else select cmodule frame value rest
        _ -> select cmodule frame value rest

evalValue :: CModule -> Frame -> LetVal -> Sim HVal
evalValue cmodule frame value = case value of
    LValArg argument -> evalArg cmodule frame argument
    LValApp _ _ -> failWith (HeapUnsupported FeatureApplication)
    LValPap _ _ -> failWith (HeapUnsupported FeaturePartialApplication)
    LValClosure _ _ -> failWith (HeapUnsupported FeatureClosure)
    LValDirect target arguments -> do
        declaration <- maybe (failWith (HeapUnknownDeclaration target)) pure (Map.lookup target (cmoduleDeclarations cmodule))
        values <- mapM (evalArg cmodule frame) arguments
        callWith cmodule declaration values
    LValCtor tag arguments -> do
        values <- mapM (evalArg cmodule frame) arguments
        build tag values
    LValProj index source -> do
        pointer <- lookupVar frame source
        case pointer of
            HPtr identifier -> do
                object <- liveObject identifier
                when (objReset object || index < 0 || index >= length (objFields object)) (failWith (HeapInvalidProjection source index))
                let field = objFields object !! index
                retain field
                pure field
            _ -> failWith (HeapInvalidProjection source index)
    LValPrim operation arguments -> primitive cmodule frame operation arguments
    LValReset source capacity -> do
        subject <- lookupVar frame source
        reset subject capacity
    LValReuse token tag arguments -> do
        tokenValue <- lookupVar frame token
        values <- mapM (evalArg cmodule frame) arguments
        reuse tokenValue tag values

build :: CtorTag -> [HVal] -> Sim HVal
build tag values
    | length values /= ctorArity tag = failWith (HeapConstructorArity tag (length values))
    | null values = pure (HNullary tag)
    | otherwise = allocate tag values

reset :: HVal -> Int -> Sim HVal
reset subject capacity = do
    forced <- gets (heapForceShared . hsOptions)
    unique <- case subject of
        HPtr identifier -> do
            object <- liveObject identifier
            pure (if not (objReset object) && objRc object == 1 && objCapacity object >= capacity && not forced then Just (identifier, object) else Nothing)
        _ -> pure Nothing
    case unique of
        Just (identifier, object) -> do
            store identifier object{objFields = replicate (objCapacity object) HErased, objReset = True}
            mapM_ release (objFields object)
            bump (\stats -> stats{heapReuseHits = heapReuseHits stats + 1})
            pure (HToken identifier)
        Nothing -> do
            bump (\stats -> stats{heapReuseMisses = heapReuseMisses stats + 1})
            release subject
            pure HNullToken
  where
    bump :: (HeapStats -> HeapStats) -> Sim ()
    bump update = modify' (\state -> state{hsStats = update (hsStats state)})

reuse :: HVal -> CtorTag -> [HVal] -> Sim HVal
reuse token tag values = case token of
    HNullToken -> build tag values
    HToken identifier -> do
        object <- liveObject identifier
        unless (objReset object && objRc object == 1) (failWith HeapBadReuseToken)
        when (length values /= ctorArity tag) (failWith (HeapConstructorArity tag (length values)))
        when (length values > objCapacity object) (failWith (HeapReuseCapacity (length values) (objCapacity object)))
        if null values
            then free identifier >> pure (HNullary tag)
            else do
                store identifier object{objTag = tag, objCapacity = length values, objFields = values, objReset = False}
                pure (HPtr identifier)
    _ -> failWith HeapBadReuseToken

primitive :: CModule -> Frame -> LPrimOp -> [Arg] -> Sim HVal
primitive cmodule frame operation arguments = case operation of
    LPrimIO _ -> failWith (HeapUnsupported (FeatureEffect operation))
    LPrimPure _ -> do
        values <- mapM (evalArg cmodule frame) arguments
        inputs <- mapM toLir values
        case applyPrimitive lirModule operation inputs of
            Left failure -> failWith (HeapPrimitiveFailure operation failure)
            Right result -> fromLir result
  where
    lirModule = LModule (Map.map (\tag -> LConTag (ctorIndex tag) (ctorName tag) (ctorArity tag)) (cmoduleConstructors cmodule)) Map.empty
    toLir value = case value of
        HLit literal -> pure (LValLit literal)
        HErased -> pure LValErased
        HNullary tag -> pure (LValCon (LConTag (ctorIndex tag) (ctorName tag) (ctorArity tag)) [])
        _ -> failWith (HeapUnsupported (FeatureHeapPrimitive operation))
    fromLir result = case result of
        LValLit literal -> immediateLiteral literal
        LValErased -> pure HErased
        LValCon tag []
            | Just known <- Map.lookup (conName tag) (cmoduleConstructors cmodule) -> pure (HNullary known)
        _ -> failWith (HeapUnsupported (FeatureHeapPrimitive operation))
