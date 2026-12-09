-- | A pure reference-counting heap simulator for counted, closed LCNF. It
-- executes the inserted @inc@, @dec@, @reset@ and @reuse@ operations against a
-- model of the runtime heap, independently of the C runtime, and reports the
-- allocation, free and reuse counts. Anything whose ownership is not modelled
-- (closures, effects) is rejected.
module Compiler.LCNF.Heap
    ( HeapOptions (..)
    , defaultHeapOptions
    , HeapStats (..)
    , HeapResult (..)
    , HeapError (..)
    , HeapFeature (..)
    , simulateHeap
    ) where

import AST (Identifier, Literal (..), PrimOp (..))
import Compiler.LCNF
import Compiler.LCNF.Eval (CValue (..))
import Compiler.LCNF.RC (RCLintError, lintRC)
import Compiler.LIR (LConTag (..), LModule (..), LPrimOp (..))
import Compiler.LIR.Eval (EvalError, LValue (LValCon, LValErased, LValLit), applyPrimitive)
import Control.Monad (replicateM_, unless, when)
import Control.Monad.State.Strict (StateT, get, gets, lift, modify', put, runStateT)
import qualified Data.Map.Strict as Map
import Data.Map.Strict (Map)
import qualified Data.Text as Text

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
    | FeatureGlobalValue !Identifier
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
    | HeapExpectedConstructor !Int
    | HeapExpectedApplication !HVal
    | HeapEmptyApplication
    | HeapExpectedArray !HVal
    | HeapArrayLengthOutOfRange !Integer
    | HeapArrayIndexOutOfBounds !Integer !Int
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
    , objPayload :: !ObjectPayload
    }

-- | A constructor block (tag, capacity, fields, whether it is a reset token) or
-- a partial application (target, its arity, captured arguments).
data ObjectPayload
    = ConstructorObject !CtorTag !Int ![HVal] !Bool
    | PapObject !Identifier !Int ![HVal]
    | LiteralObject !Literal
    | ArrayObject ![HVal]

isResetObject :: Object -> Bool
isResetObject object = case objPayload object of
    ConstructorObject _ _ _ isReset -> isReset
    _ -> False

-- | The references an object holds.
children :: Object -> [HVal]
children object = case objPayload object of
    ConstructorObject _ _ fields _ -> fields
    PapObject _ _ captures -> captures
    LiteralObject _ -> []
    ArrayObject elements -> elements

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
allocate tag fields = allocateObject (ConstructorObject tag (length fields) fields False)

allocateObject :: ObjectPayload -> Sim HVal
allocateObject payload = do
    state <- get
    let identifier = hsNext state
        objects = Map.insert identifier (Object 1 payload) (hsObjects state)
        stats = hsStats state
        stats' = stats{heapAllocations = heapAllocations stats + 1, heapPeakLiveObjects = max (heapPeakLiveObjects stats) (Map.size objects)}
    put state{hsObjects = objects, hsNext = identifier + 1, hsStats = stats'}
    pure (HPtr identifier)

liveObject :: Int -> Sim Object
liveObject identifier = do
    objects <- gets hsObjects
    maybe (failWith (HeapDeadObject identifier)) pure (Map.lookup identifier objects)

liveConstructor :: Int -> Sim (Int, CtorTag, Int, [HVal], Bool)
liveConstructor identifier = do
    object <- liveObject identifier
    case objPayload object of
        ConstructorObject tag capacity fields isReset -> pure (objRc object, tag, capacity, fields, isReset)
        _ -> failWith (HeapExpectedConstructor identifier)

store :: Int -> Object -> Sim ()
store identifier object = modify' (\state -> state{hsObjects = Map.insert identifier object (hsObjects state)})

free :: Int -> Sim ()
free identifier = modify' (\state -> state{hsObjects = Map.delete identifier (hsObjects state), hsStats = (hsStats state){heapFrees = heapFrees (hsStats state) + 1}})

retain :: HVal -> Sim ()
retain value = case value of
    HPtr identifier -> do
        object <- liveObject identifier
        when (isResetObject object) (failWith (HeapDeadObject identifier))
        store identifier object{objRc = objRc object + 1}
    HToken identifier -> do
        object <- liveObject identifier
        unless (isResetObject object) (failWith (HeapDeadObject identifier))
        store identifier object{objRc = objRc object + 1}
    _ -> pure ()

release :: HVal -> Sim ()
release value = case value of
    HPtr identifier -> do
        object <- liveObject identifier
        when (isResetObject object) (failWith (HeapDeadObject identifier))
        if objRc object > 1
            then store identifier object{objRc = objRc object - 1}
            else do
                free identifier
                mapM_ release (children object)
    HToken identifier -> do
        object <- liveObject identifier
        unless (isResetObject object) (failWith (HeapDeadObject identifier))
        if objRc object > 1
            then store identifier object{objRc = objRc object - 1}
            else free identifier
    _ -> pure ()

-- ---- values ----

fixnumRange :: Integer -> Bool
fixnumRange n = n >= -(2 ^ (62 :: Int)) && n <= 2 ^ (62 :: Int) - 1

-- | A literal written in the program: floats and strings are immortal statics,
-- so only an integer outside the fixnum range allocates.
sourceLiteral :: Literal -> Sim HVal
sourceLiteral literal = case literal of
    LitInt n | not (fixnumRange n) -> allocateObject (LiteralObject literal)
    _ -> pure (HLit literal)

-- | A literal the runtime creates (a caller's argument or a primitive's
-- result): every float, nonempty string and large integer is one object.
runtimeLiteral :: Literal -> Sim HVal
runtimeLiteral literal = case literal of
    LitInt n | not (fixnumRange n) -> allocateObject (LiteralObject literal)
    LitFloat _ -> allocateObject (LiteralObject literal)
    LitString text | not (Text.null text) -> allocateObject (LiteralObject literal)
    _ -> pure (HLit literal)

-- | The literal a value holds, if it is one.
literalValue :: HVal -> Sim (Maybe Literal)
literalValue value = case value of
    HLit literal -> pure (Just literal)
    HPtr identifier -> do
        object <- liveObject identifier
        pure $ case objPayload object of
            LiteralObject literal -> Just literal
            _ -> Nothing
    _ -> pure Nothing

-- | Pattern equality as the runtime compares it: NaN matches nothing and the
-- two zeros match.
literalMatches :: Literal -> Literal -> Bool
literalMatches (LitFloat actual) (LitFloat pattern) = not (isNaN actual || isNaN pattern) && actual == pattern
literalMatches actual pattern = actual == pattern

importValue :: CModule -> CValue -> Sim HVal
importValue cmodule value = case value of
    CValLit literal -> runtimeLiteral literal
    CValErased -> pure HErased
    CValCon tag fields
        | length fields /= ctorArity tag -> failWith (HeapConstructorArity tag (length fields))
        | null fields -> pure (HNullary tag)
        | otherwise -> mapM (importValue cmodule) fields >>= allocate tag
    CValArray elements -> mapM (importValue cmodule) elements >>= allocateObject . ArrayObject
    _ -> failWith (HeapUnsupported FeatureInput)

exportValue :: HVal -> Sim CValue
exportValue value = case value of
    HLit literal -> pure (CValLit literal)
    HErased -> pure CValErased
    HNullary tag -> pure (CValCon tag [])
    HPtr identifier -> do
        object <- liveObject identifier
        case objPayload object of
            ConstructorObject tag _ fields False -> CValCon tag <$> mapM exportValue fields
            ConstructorObject _ _ _ True -> failWith (HeapDeadObject identifier)
            LiteralObject literal -> pure (CValLit literal)
            ArrayObject elements -> CValArray <$> mapM exportValue elements
            PapObject {} -> failWith (HeapUnsupported FeatureInput)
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
    ALit literal -> sourceLiteral literal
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
    AltLit literal body : rest -> do
        actual <- literalValue value
        if maybe False (`literalMatches` literal) actual
            then exec cmodule frame body
            else select cmodule frame value rest
    AltCtor tag binders body : rest -> case value of
        HNullary actual | actual == tag && null binders -> exec cmodule frame body
        HPtr identifier -> do
            (_, actual, _, fields, isReset) <- liveConstructor identifier
            if isReset
                then failWith (HeapDeadObject identifier)
                else
                    if actual == tag && length binders == length fields
                        then do
                            mapM_ retain fields
                            exec cmodule frame{frameEnv = foldr (uncurry Map.insert) (frameEnv frame) (zip binders fields)} body
                        else select cmodule frame value rest
        _ -> select cmodule frame value rest

evalValue :: CModule -> Frame -> LetVal -> Sim HVal
evalValue cmodule frame value = case value of
    LValArg argument -> evalArg cmodule frame argument
    LValApp function arguments -> do
        when (null arguments) (failWith HeapEmptyApplication)
        callee <- lookupVar frame function
        values <- mapM (evalArg cmodule frame) arguments
        applyMany cmodule callee values
    LValPap target arguments -> do
        declaration <- maybe (failWith (HeapUnknownDeclaration target)) pure (Map.lookup target (cmoduleDeclarations cmodule))
        captures <- mapM (evalArg cmodule frame) arguments
        allocateObject (PapObject target (length (funParams declaration)) captures)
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
                (_, _, _, fields, isReset) <- liveConstructor identifier
                when (isReset || index < 0 || index >= length fields) (failWith (HeapInvalidProjection source index))
                let field = fields !! index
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
            pure $ case objPayload object of
                ConstructorObject tag cap fields False | objRc object == 1 && cap >= capacity && not forced -> Just (identifier, tag, cap, fields)
                _ -> Nothing
        _ -> pure Nothing
    case unique of
        Just (identifier, tag, cap, fields) -> do
            store identifier (Object 1 (ConstructorObject tag cap (replicate cap HErased) True))
            mapM_ release fields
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
        (rc, _, capacity, _, isReset) <- liveConstructor identifier
        unless (isReset && rc == 1) (failWith HeapBadReuseToken)
        when (length values /= ctorArity tag) (failWith (HeapConstructorArity tag (length values)))
        when (length values > capacity) (failWith (HeapReuseCapacity (length values) capacity))
        if null values
            then free identifier >> pure (HNullary tag)
            else do
                store identifier (Object rc (ConstructorObject tag (length values) values False))
                pure (HPtr identifier)
    _ -> failWith HeapBadReuseToken

primitive :: CModule -> Frame -> LPrimOp -> [Arg] -> Sim HVal
primitive cmodule frame operation arguments = case operation of
    LPrimIO _ -> failWith (HeapUnsupported (FeatureEffect operation))
    LPrimPure ArrayNew -> do
        values <- mapM (evalArg cmodule frame) arguments
        case values of
            [HLit (LitInt count), initial]
                | count >= 0 && count <= maxArrayLength -> do
                    replicateM_ (fromInteger count) (retain initial)
                    allocateObject (ArrayObject (replicate (fromInteger count) initial))
                | otherwise -> failWith (HeapArrayLengthOutOfRange count)
            _ -> failWith (HeapUnsupported (FeatureHeapPrimitive operation))
    LPrimPure ArrayLength -> do
        values <- mapM (evalArg cmodule frame) arguments
        case values of
            [array] -> (\(_, elements) -> HLit (LitInt (fromIntegral (length elements)))) <$> liveArray array
            _ -> failWith (HeapUnsupported (FeatureHeapPrimitive operation))
    LPrimPure ArrayGet -> do
        values <- mapM (evalArg cmodule frame) arguments
        case values of
            [array, HLit (LitInt position)] -> do
                (_, elements) <- liveArray array
                element <- arrayPosition elements position
                retain element
                pure element
            _ -> failWith (HeapUnsupported (FeatureHeapPrimitive operation))
    LPrimPure ArraySet -> do
        values <- mapM (evalArg cmodule frame) arguments
        case values of
            [array, HLit (LitInt position), replacement] -> do
                (identifier, elements) <- liveArray array
                slot <- arrayPosition elements position >> pure (fromInteger position)
                object <- liveObject identifier
                let updated = take slot elements ++ replacement : drop (slot + 1) elements
                    old = elements !! slot
                if objRc object == 1
                    then do
                        store identifier object{objPayload = ArrayObject updated}
                        release old
                        pure array
                    else do
                        mapM_ retain (take slot elements ++ drop (slot + 1) elements)
                        copy <- allocateObject (ArrayObject updated)
                        release array
                        pure copy
            _ -> failWith (HeapUnsupported (FeatureHeapPrimitive operation))
    LPrimPure _ -> do
        values <- mapM (evalArg cmodule frame) arguments
        inputs <- mapM toLir values
        case applyPrimitive lirModule operation inputs of
            Left failure -> failWith (HeapPrimitiveFailure operation failure)
            Right result -> fromLir result
  where
    unsupported = failWith (HeapUnsupported (FeatureHeapPrimitive operation))
    lirTag tag = LConTag (ctorIndex tag) (ctorName tag) (ctorArity tag)
    lirModule = LModule (Map.map lirTag (cmoduleConstructors cmodule)) Map.empty
    -- Primitive inputs are borrowed: reading them leaves every count alone.
    toLir value = case value of
        HLit literal -> pure (LValLit literal)
        HErased -> pure LValErased
        HNullary tag -> pure (LValCon (lirTag tag) [])
        HPtr identifier -> do
            object <- liveObject identifier
            case objPayload object of
                LiteralObject literal -> pure (LValLit literal)
                ConstructorObject tag _ fields False -> LValCon (lirTag tag) <$> mapM toLir fields
                _ -> unsupported
        _ -> unsupported
    -- Results are fresh values, allocated as the runtime allocates them.
    fromLir result = case result of
        LValLit literal -> runtimeLiteral literal
        LValErased -> pure HErased
        LValCon tag fields
            | Just known <- Map.lookup (conName tag) (cmoduleConstructors cmodule) -> mapM fromLir fields >>= build known
        _ -> unsupported

maxArrayLength :: Integer
maxArrayLength = 1000000

-- | The identifier and elements of a live array value.
liveArray :: HVal -> Sim (Int, [HVal])
liveArray value = case value of
    HPtr identifier -> do
        object <- liveObject identifier
        case objPayload object of
            ArrayObject elements -> pure (identifier, elements)
            _ -> failWith (HeapExpectedArray value)
    _ -> failWith (HeapExpectedArray value)

-- | The element at a position, checked against the array's length.
arrayPosition :: [HVal] -> Integer -> Sim HVal
arrayPosition elements position
    | position < 0 || position >= fromIntegral (length elements) = failWith (HeapArrayIndexOutOfBounds position (length elements))
    | otherwise = pure (elements !! fromInteger position)

-- | Applies a function value to arguments one at a time, as the runtime's
-- generic application does. The original function is borrowed, every argument
-- is consumed, and each intermediate partial application is released once the
-- next application has taken what it needs.
applyMany :: CModule -> HVal -> [HVal] -> Sim HVal
applyMany cmodule = go False
  where
    go _ _ [] = failWith HeapEmptyApplication
    go intermediate current (argument : rest) = do
        result <- applyOne cmodule current argument
        when intermediate (release current)
        if null rest then pure result else go True result rest

applyOne :: CModule -> HVal -> HVal -> Sim HVal
applyOne cmodule current argument = case current of
    HPtr identifier -> do
        object <- liveObject identifier
        case objPayload object of
            PapObject target arity captures -> do
                declaration <- maybe (failWith (HeapUnknownDeclaration target)) pure (Map.lookup target (cmoduleDeclarations cmodule))
                let params = funParams declaration
                    everything = captures ++ [argument]
                when (length params /= arity) (failWith (HeapArityMismatch target (length params) arity))
                case compare (length everything) arity of
                    LT -> do
                        -- Extending takes a reference to every capture; the new argument moves in.
                        mapM_ retain captures
                        allocateObject (PapObject target arity everything)
                    EQ -> do
                        -- Saturating hands the callee an owned reference for each owned capture.
                        sequence_ [retain capture | (param, capture) <- zip params captures, not (borrowedParam param)]
                        result <- callWith cmodule declaration everything
                        when (any borrowedParam (drop (length captures) params)) (release argument)
                        pure result
                    GT -> failWith (HeapArityMismatch target arity (length everything))
            _ -> failWith (HeapExpectedApplication current)
    _ -> failWith (HeapExpectedApplication current)
