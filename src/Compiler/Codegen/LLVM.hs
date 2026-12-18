{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-08
-- modified: 2026-12-18

{- | textual llvm 21 with opaque pointers and i64 runtime values for closed,
call-prepared first-order lcnf. control flow uses ssa blocks with phi nodes for
joins. closures, partial applications, strings, floats, io and big literals
are rejected with structured errors in this first slice.
-}
module Compiler.Codegen.LLVM (
    LLVMError (..),
    renderLLVM,
    mangleIdentifier,
) where

import AST (Identifier (..), Literal (..), PrimOp (..))
import Compiler.LCNF
import Compiler.LCNF.Lint (LCNFLintError, lintClosedLCNF)
import Compiler.LIR (LPrimOp (..))
import Control.Monad (forM, forM_, when, zipWithM_)
import Control.Monad.State.Strict (StateT, evalStateT, get, gets, lift, modify', put)
import qualified Data.ByteString as ByteString
import Data.Char (ord, toUpper)
import Data.List (sortOn)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import qualified Data.Text.Encoding as Encoding
import Data.Word (Word64, Word8)
import GHC.Float (castDoubleToWord64)
import Numeric (showHex)

data LLVMError
    = LLVMInvalidInput [LCNFLintError]
    | LLVMUnsupportedValue Identifier LetVal
    | LLVMUnsupportedCode Identifier Code
    | LLVMUnsupportedArgument Identifier Arg
    | LLVMUnsupportedLiteral Identifier Literal
    | LLVMUnknownVariable Identifier VarId
    | LLVMUnknownGlobal Identifier Identifier
    | LLVMInvalidConstructorArity Identifier CtorTag Int
    | LLVMInvalidCase Identifier
    deriving (Eq, Show)

{- | @amb_@ followed by the UTF-8 bytes of the identifier: ASCII letters and
digits stay, every other byte (including underscore) becomes @_hh@. the
prefix already makes a leading digit a valid symbol character, and the
encoding is injective.
-}
mangleIdentifier :: Identifier -> Text
mangleIdentifier (Identifier name) =
    "amb_" <> Text.concat (map encodeByte (ByteString.unpack (Encoding.encodeUtf8 name)))
  where
    encodeByte :: Word8 -> Text
    encodeByte byte
        | isAlphaNumeric byte = Text.singleton (toEnum (fromIntegral byte))
        | otherwise = "_" <> Text.pack (hex byte)
    isAlphaNumeric byte =
        (byte >= 48 && byte <= 57) || (byte >= 65 && byte <= 90) || (byte >= 97 && byte <= 122)
    hex byte = let digits = showHex byte "" in if length digits == 1 then '0' : digits else digits

fastSymbol :: Identifier -> Text
fastSymbol name = mangleIdentifier name <> "_fast"

slowSymbol :: Identifier -> Text
slowSymbol name = mangleIdentifier name <> "_clos"

data Block = Block
    { blockLabel :: !Text
    , blockInstructions :: ![Text]
    , blockTerminator :: !Text
    }

data GenState = GenState
    { genCounter :: !Int
    , genBlocks :: ![Block]
    , genLabel :: !Text
    , genInstructions :: ![Text]
    , genPhis :: !(Map JoinId [[(Text, Text)]])
    , genJoinParams :: !(Map JoinId [VarId])
    , genPrologue :: ![Text]
    }

data Env = Env
    { envVars :: !(Map VarId Text)
    , envJoins :: !(Map JoinId Text)
    , envPool :: !(Map Text Int)
    , envInts :: !(Map Integer Int)
    , envFloats :: !(Map Word64 Int)
    }

type Gen = StateT GenState (Either LLVMError)

failWith :: LLVMError -> Gen a
failWith = lift . Left

renderLLVM :: CModule -> Either LLVMError Text
renderLLVM cmodule = do
    either (Left . LLVMInvalidInput) Right (lintClosedLCNF cmodule)
    let pool = stringPool cmodule
        ints = integerPool cmodule
        floats = floatPool cmodule
    functions <- mapM (renderFunction cmodule pool ints floats) (Map.elems (cmoduleDeclarations cmodule))
    pure (Text.unlines (stringGlobals pool ++ floatGlobals floats ++ integerGlobals ints ++ declarations ++ concat functions))

{- | every nonempty string literal, deduplicated, numbered in ascending text
order. the empty string is the immediate empty list.
-}
stringPool :: CModule -> Map Text Int
stringPool cmodule =
    Map.fromList (zip (Set.toAscList (Set.fromList [text | LitString text <- moduleLiterals cmodule, not (Text.null text)])) [0 ..])

{- | every float literal by its exact bits, so the two zeros and distinct NaNs
stay distinct, numbered in ascending bit order.
-}
floatPool :: CModule -> Map Word64 Int
floatPool cmodule =
    Map.fromList (zip (Set.toAscList (Set.fromList [castDoubleToWord64 n | LitFloat n <- moduleLiterals cmodule])) [0 ..])

{- | every integer literal outside the fixnum range, numbered in ascending
numeric order.
-}
integerPool :: CModule -> Map Integer Int
integerPool cmodule =
    Map.fromList (zip (Set.toAscList (Set.fromList [n | LitInt n <- moduleLiterals cmodule, not (isFixnum n)])) [0 ..])

isFixnum :: Integer -> Bool
isFixnum n = n >= -(2 ^ (62 :: Int)) && n <= 2 ^ (62 :: Int) - 1

-- | every literal in the module: arguments and case alternatives.
moduleLiterals :: CModule -> [Literal]
moduleLiterals cmodule = concatMap (codeStrings . funBody) (Map.elems (cmoduleDeclarations cmodule))
  where
    codeStrings code = case code of
        CLet _ value rest -> valueStrings value ++ codeStrings rest
        CLetRec bindings rest -> concatMap (valueStrings . snd) bindings ++ codeStrings rest
        CJoin _ _ rhs body -> codeStrings rhs ++ codeStrings body
        CJump _ args -> concatMap argumentStrings args
        CCase _ alternatives -> concatMap alternativeStrings alternatives
        CInc _ rest -> codeStrings rest
        CDec _ rest -> codeStrings rest
        CReturn arg -> argumentStrings arg
        CTailCall _ args -> concatMap argumentStrings args
        CUnreachable -> []
    valueStrings value = case value of
        LValArg arg -> argumentStrings arg
        LValApp _ args -> concatMap argumentStrings args
        LValDirect _ args -> concatMap argumentStrings args
        LValPap _ args -> concatMap argumentStrings args
        LValClosure _ body -> codeStrings body
        LValCtor _ args -> concatMap argumentStrings args
        LValProj _ _ -> []
        LValPrim _ args -> concatMap argumentStrings args
        LValReset _ _ -> []
        LValReuse _ _ args -> concatMap argumentStrings args
    argumentStrings arg = case arg of
        ALit literal -> [literal]
        _ -> []
    alternativeStrings alternative = case alternative of
        AltCtor _ _ body -> codeStrings body
        AltLit literal body -> literal : codeStrings body
        AltDefault body -> codeStrings body

integerSymbol :: Int -> Text
integerSymbol index = "@.amb.int." <> Text.pack (show index)

integerGlobals :: Map Integer Int -> [Text]
integerGlobals ints =
    [ integerSymbol index <> " = private unnamed_addr constant [" <> Text.pack (show (length digits)) <> " x i8] c\"" <> Text.concat ["\\" <> hexDigits (ord character) | character <- digits] <> "\""
    | (n, index) <- sortOn snd (Map.toList ints)
    , let digits = show n
    ]
        ++ ["" | not (Map.null ints)]
  where
    hexDigits code = let text = map toUpper (showHex code "") in Text.pack (if length text == 1 then '0' : text else text)

stringSymbol :: Int -> Text
stringSymbol index = "@.amb.str." <> Text.pack (show index)

stringDataSymbol :: Int -> Text
stringDataSymbol index = "@.amb.str.data." <> Text.pack (show index)

floatSymbol :: Int -> Text
floatSymbol index = "@.amb.float." <> Text.pack (show index)

-- | a constant address of a static immortal object, as a value operand.
staticOperand :: Text -> Text
staticOperand symbol = "ptrtoint (ptr " <> symbol <> " to i64)"

-- | immortal float objects with the layout of @AmbFloat@.
floatGlobals :: Map Word64 Int -> [Text]
floatGlobals pool =
    [ floatSymbol index <> " = private constant { i32, i16, i8, i8, double } { i32 -1, i16 0, i8 2, i8 0, double " <> hexDouble bits <> " }, align 8"
    | (bits, index) <- sortOn snd (Map.toList pool)
    ]

stringGlobals :: Map Text Int -> [Text]
stringGlobals pool =
    concat
        [ [ stringDataSymbol index <> " = private unnamed_addr constant [" <> Text.pack (show (ByteString.length bytes)) <> " x i8] " <> literal bytes
          , stringSymbol index <> " = private constant { i32, i16, i8, i8, i64, i64, ptr, ptr } { i32 -1, i16 1, i8 4, i8 0, i64 " <> Text.pack (show (ByteString.length bytes)) <> ", i64 " <> Text.pack (show (Text.length text)) <> ", ptr " <> stringDataSymbol index <> ", ptr null }, align 8"
          ]
        | (text, index) <- sortOn snd (Map.toList pool)
        , let bytes = Encoding.encodeUtf8 text
        ]
        ++ ["declare i64 @" <> helper <> "(i64, i64)" | helper <- ["amb_string_append", "amb_string_eq", "amb_string_index", "amb_string_slice", "amb_array_new", "amb_array_get"]]
        ++ ["declare i64 @amb_array_length(i64)", "declare i64 @amb_array_set(i64, i64, i64)"]
        ++ ["declare i64 @" <> helper <> "(i64)" | helper <- ["amb_string_length", "amb_string_to_list", "amb_list_to_string", "amb_int_to_string", "amb_float_to_string", "amb_char_to_string"]]
        ++ ["declare i64 @" <> helper <> "(i64, i64)" | helper <- ["amb_io_putstr", "amb_io_putstrln", "amb_io_readfile"]]
        ++ ["declare i64 @amb_io_getline(i64)", "declare i64 @amb_io_writefile(i64, i64, i64)"]
        ++ [""]
  where
    literal bytes
        | ByteString.null bytes = "zeroinitializer"
        | otherwise = "c\"" <> Text.concat ["\\" <> hexByte byte | byte <- ByteString.unpack bytes] <> "\""
    hexByte byte = let digits = map toUpper (showHex byte "") in Text.pack (if length digits == 1 then '0' : digits else digits)

declarations :: [Text]
declarations =
    [ "declare i64 @amb_alloc_con(i16 zeroext, i8 zeroext)"
    , "declare i64 @amb_con_get(i64, i8 zeroext)"
    , "declare void @amb_con_set(i64, i8 zeroext, i64)"
    , "declare zeroext i16 @amb_value_tag(i64)"
    , "declare i64 @amb_reset(i64, i8 zeroext)"
    , "declare i64 @amb_reuse(i64, i16 zeroext, i8 zeroext)"
    , "declare i64 @amb_alloc_pap(ptr, ptr, i16 zeroext, i16 zeroext, ptr)"
    , "declare i64 @amb_apply1(i64, i64)"
    , "declare void @amb_inc(i64)"
    , "declare void @amb_dec(i64)"
    , "declare i64 @amb_float_new(double)"
    , "declare i64 @amb_string_new(ptr, i64)"
    , "declare i64 @amb_int_from_decimal(ptr, i64)"
    , "declare zeroext i16 @amb_pap_count(ptr)"
    , "declare i64 @amb_pap_arg(ptr, i16 zeroext)"
    , "declare i64 @amb_pap_extend(ptr, i64)"
    ]
        ++ ["declare i64 @" <> helper <> "(i64, i64)" | helper <- ["amb_int_add", "amb_int_sub", "amb_int_mul", "amb_int_div", "amb_int_mod", "amb_int_pow", "amb_int_eq", "amb_int_ne", "amb_int_lt", "amb_int_le", "amb_int_gt", "amb_int_ge", "amb_bool_eq", "amb_char_eq"]]
        ++ ["declare i64 @" <> helper <> "(i64, i64)" | helper <- ["amb_float_add", "amb_float_sub", "amb_float_mul", "amb_float_div", "amb_float_eq", "amb_float_pattern_eq", "amb_float_lt", "amb_float_le", "amb_float_gt", "amb_float_ge"]]
        ++ ["declare i64 @" <> helper <> "(i64)" | helper <- ["amb_nat_to_int", "amb_int_neg", "amb_char_to_int", "amb_int_to_char", "amb_float_neg", "amb_float_sqrt", "amb_float_sin", "amb_float_cos", "amb_float_exp", "amb_float_log", "amb_int_to_float", "amb_float_to_int", "amb_float_truncate"]]
        ++ [""]

varName :: VarId -> Text
varName (VarId n) = "%v" <> Text.pack (show n)

renderFunction :: CModule -> Map Text Int -> Map Integer Int -> Map Word64 Int -> FunDecl -> Either LLVMError [Text]
renderFunction cmodule pool ints floats declaration = do
    let name = funName declaration
        params = funParams declaration
        parameterList = Text.intercalate ", " ["i64 " <> varName (paramId p) | p <- params]
        env = Env (Map.fromList [(paramId p, varName (paramId p)) | p <- params]) Map.empty pool ints floats
        initial = GenState 0 [] "entry" [] Map.empty Map.empty []
    blocks <- evalStateT (compileCode cmodule name (length params) env (funBody declaration) >> finalize) initial
    let fast = ["define fastcc i64 @" <> fastSymbol name <> "(" <> parameterList <> ") {"] ++ concatMap renderBlock blocks ++ ["}"]
        wrapper =
            [ "define i64 @" <> mangleIdentifier name <> "(" <> parameterList <> ") {"
            , "entry:"
            , "  %result = call fastcc i64 @" <> fastSymbol name <> "(" <> parameterList' params <> ")"
            , "  ret i64 %result"
            , "}"
            , ""
            ]
    slow <- slowEntry declaration
    pure (fast ++ [""] ++ wrapper ++ slow)
  where
    parameterList' params = Text.intercalate ", " ["i64 " <> varName (paramId p) | p <- params]

{- | the closure-calling entry of a declaration: saturates the partial
application with its captures and the new argument, or extends it.
-}
slowEntry :: FunDecl -> Either LLVMError [Text]
slowEntry declaration
    | arity == 0 = Right []
    | arity > 65535 = Left (LLVMInvalidCase name)
    | otherwise =
        Right $
            [ "define i64 @" <> slowSymbol name <> "(ptr %pap, i64 %arg) {"
            , "entry:"
            , "  %count = call zeroext i16 @amb_pap_count(ptr %pap)"
            , "  %full = icmp eq i16 %count, " <> Text.pack (show (arity - 1))
            , "  br i1 %full, label %saturate, label %extend"
            , "saturate:"
            ]
                ++ [ "  %a" <> Text.pack (show index) <> " = call i64 @amb_pap_arg(ptr %pap, i16 " <> Text.pack (show index) <> ")"
                   | index <- [0 .. arity - 2]
                   ]
                ++ ["  call void @amb_inc(i64 %a" <> Text.pack (show index) <> ")" | (index, param) <- zip [0 :: Int ..] (take (arity - 1) params), not (paramBorrowed param)]
                ++ ["  %result = call fastcc i64 @" <> fastSymbol name <> "(" <> Text.intercalate ", " (["i64 %a" <> Text.pack (show index) | index <- [0 .. arity - 2]] ++ ["i64 %arg"]) <> ")"]
                ++ ["  call void @amb_dec(i64 %arg)" | paramBorrowed (last params)]
                ++ [ "  ret i64 %result"
                   , "extend:"
                   , "  %extended = call i64 @amb_pap_extend(ptr %pap, i64 %arg)"
                   , "  ret i64 %extended"
                   , "}"
                   , ""
                   ]
  where
    name = funName declaration
    params = funParams declaration
    arity = length params

renderBlock :: Block -> [Text]
renderBlock block = [blockLabel block <> ":"] ++ map ("  " <>) (blockInstructions block ++ [blockTerminator block])

-- | expands phi markers once every incoming edge is known.
finalize :: Gen [Block]
finalize = do
    state <- get
    expanded <- forM (reverse (genBlocks state)) $ \block -> do
        instructions <- fmap concat (mapM (expand state) (blockInstructions block))
        pure block{blockInstructions = instructions}
    pure $ case expanded of
        entry : rest -> entry{blockInstructions = reverse (genPrologue state) ++ blockInstructions entry} : rest
        [] -> []
  where
    expand state instruction
        | Just rest <- Text.stripPrefix "@@phi:" instruction = do
            let join = JoinId (read (Text.unpack rest))
                params = Map.findWithDefault [] join (genJoinParams state)
                incoming = Map.findWithDefault [] join (genPhis state)
            forM (zip params incoming) $ \(param, edges) ->
                pure $
                    if null edges
                        then varName param <> " = add i64 0, 0"
                        else varName param <> " = phi i64 " <> Text.intercalate ", " ["[ " <> operand <> ", %" <> label <> " ]" | (operand, label) <- edges]
        | otherwise = pure [instruction]

freshId :: Gen Int
freshId = do
    state <- get
    put state{genCounter = genCounter state + 1}
    pure (genCounter state)

freshTemp :: Gen Text
freshTemp = (\n -> "%t" <> Text.pack (show n)) <$> freshId

freshLabel :: Text -> Gen Text
freshLabel prefix = (\n -> prefix <> Text.pack (show n)) <$> freshId

emit :: Text -> Gen ()
emit instruction = modify' (\state -> state{genInstructions = instruction : genInstructions state})

finish :: Text -> Gen ()
finish terminator = modify' $ \state ->
    state
        { genBlocks = Block (genLabel state) (reverse (genInstructions state)) terminator : genBlocks state
        , genInstructions = []
        , genLabel = ""
        }

startBlock :: Text -> Gen ()
startBlock label = modify' (\state -> state{genLabel = label, genInstructions = []})

lookupVar :: Identifier -> Env -> VarId -> Gen Text
lookupVar name env v = maybe (failWith (LLVMUnknownVariable name v)) pure (Map.lookup v (envVars env))

argument :: CModule -> Identifier -> Env -> Arg -> Gen Text
argument cmodule name env arg = case arg of
    AVar v -> lookupVar name env v
    AErased -> pure "10"
    ALit (LitInt n)
        | isFixnum n -> pure (Text.pack (show (n * 2 + 1)))
        | Just index <- Map.lookup n (envInts env) -> do
            boxed <- freshTemp
            emit (boxed <> " = call i64 @amb_int_from_decimal(ptr " <> integerSymbol index <> ", i64 " <> Text.pack (show (length (show n))) <> ")")
            pure boxed
        | otherwise -> failWith (LLVMUnsupportedLiteral name (LitInt n))
    ALit (LitChar c) -> pure (Text.pack (show (ord c * 256 + 6)))
    ALit (LitFloat number) -> case Map.lookup (castDoubleToWord64 number) (envFloats env) of
        Just index -> pure (staticOperand (floatSymbol index))
        Nothing -> failWith (LLVMUnsupportedLiteral name (LitFloat number))
    ALit (LitString text)
        | Text.null text -> pure "2"
        | Just index <- Map.lookup text (envPool env) -> pure (staticOperand (stringSymbol index))
        | otherwise -> failWith (LLVMUnsupportedLiteral name (LitString text))
    AGlobal target -> case Map.lookup target (cmoduleConstructors cmodule) of
        Just tag | ctorArity tag == 0 -> pure (Text.pack (show (ctorIndex tag * 256 + 2)))
        _ -> failWith (LLVMUnsupportedArgument name arg)

-- | the exact ieee bits as an llvm hexadecimal double constant.
hexDouble :: Word64 -> Text
hexDouble bits =
    let digits = map toUpper (showHex bits "")
     in Text.pack ("0x" ++ replicate (16 - length digits) '0' ++ digits)

arguments :: CModule -> Identifier -> Env -> [Arg] -> Gen [Text]
arguments cmodule name env = mapM (argument cmodule name env)

typed :: [Text] -> Text
typed operands = Text.intercalate ", " ["i64 " <> operand | operand <- operands]

compileCode :: CModule -> Identifier -> Int -> Env -> Code -> Gen ()
compileCode cmodule name arity = go
  where
    go env code = case code of
        CLet param value rest -> do
            bound <- compileValue cmodule name env param value
            go env{envVars = Map.insert (paramId param) bound (envVars env)} rest
        CReturn arg -> do
            operand <- argument cmodule name env' arg
            finish ("ret i64 " <> operand)
          where
            env' = env
        CTailCall target args -> do
            operands <- arguments cmodule name env args
            result <- freshTemp
            let marker = if length args == arity then "musttail " else "tail "
            emit (result <> " = " <> marker <> "call fastcc i64 @" <> fastSymbol target <> "(" <> typed operands <> ")")
            finish ("ret i64 " <> result)
        CCase scrutinee alternatives -> do
            operand <- lookupVar name env scrutinee
            compileAlternatives env operand alternatives
        CInc v rest -> do
            operand <- lookupVar name env v
            emit ("call void @amb_inc(i64 " <> operand <> ")")
            go env rest
        CDec v rest -> do
            operand <- lookupVar name env v
            emit ("call void @amb_dec(i64 " <> operand <> ")")
            go env rest
        CJoin join params rhs body -> do
            label <- freshLabel "join"
            modify' (\state -> state{genPhis = Map.insert join (map (const []) params) (genPhis state), genJoinParams = Map.insert join (map paramId params) (genJoinParams state)})
            go env{envJoins = Map.insert join label (envJoins env)} body
            startBlock label
            emit ("@@phi:" <> Text.pack (show (unJoinId join)))
            let rhsEnv = env{envVars = foldr (\p -> Map.insert (paramId p) (varName (paramId p))) (envVars env) params, envJoins = Map.insert join label (envJoins env)}
            go rhsEnv rhs
        CJump join args -> do
            label <- maybe (failWith (LLVMUnsupportedCode name code)) pure (Map.lookup join (envJoins env))
            operands <- arguments cmodule name env args
            state <- get
            let incoming = Map.findWithDefault [] join (genPhis state)
            when (length incoming /= length operands) (failWith (LLVMUnsupportedCode name code))
            current <- gets genLabel
            let updated = [edges ++ [(operand, current)] | (edges, operand) <- zip incoming operands]
            modify' (\s -> s{genPhis = Map.insert join updated (genPhis s)})
            finish ("br label %" <> label)
        CUnreachable -> finish "unreachable"
        CLetRec _ _ -> failWith (LLVMUnsupportedCode name code)

    compileAlternatives env scrutinee alternatives = case alternatives of
        [] -> finish "unreachable"
        AltDefault body : _ -> go env body
        AltCtor tag binders body : rest -> do
            when (ctorIndex tag < 0 || ctorIndex tag > 65535) (failWith (LLVMInvalidConstructorArity name tag (length binders)))
            -- only heap objects and immediate nullary constructors have a tag;
            -- fixnums, characters and the erased token fall through.
            low2 <- freshTemp
            zeroLow <- freshTemp
            nonNull <- freshTemp
            heap <- freshTemp
            low8 <- freshTemp
            immediate <- freshTemp
            candidate <- freshTemp
            tagBlock <- freshLabel "tag"
            arm <- freshLabel "arm"
            next <- freshLabel "next"
            emit (low2 <> " = and i64 " <> scrutinee <> ", 3")
            emit (zeroLow <> " = icmp eq i64 " <> low2 <> ", 0")
            emit (nonNull <> " = icmp ne i64 " <> scrutinee <> ", 0")
            emit (heap <> " = and i1 " <> zeroLow <> ", " <> nonNull)
            emit (low8 <> " = and i64 " <> scrutinee <> ", 255")
            emit (immediate <> " = icmp eq i64 " <> low8 <> ", 2")
            emit (candidate <> " = or i1 " <> heap <> ", " <> immediate)
            finish ("br i1 " <> candidate <> ", label %" <> tagBlock <> ", label %" <> next)
            startBlock tagBlock
            tagValue <- freshTemp
            test <- freshTemp
            emit (tagValue <> " = call zeroext i16 @amb_value_tag(i64 " <> scrutinee <> ")")
            emit (test <> " = icmp eq i16 " <> tagValue <> ", " <> Text.pack (show (ctorIndex tag)))
            finish ("br i1 " <> test <> ", label %" <> arm <> ", label %" <> next)
            startBlock arm
            fields <- forM (zip [0 :: Int ..] binders) $ \(index, binder) -> do
                emit (varName binder <> " = call i64 @amb_con_get(i64 " <> scrutinee <> ", i8 " <> Text.pack (show index) <> ")")
                pure (binder, varName binder)
            go env{envVars = foldr (uncurry Map.insert) (envVars env) fields} body
            startBlock next
            compileAlternatives env scrutinee rest
        AltLit literal body : rest -> do
            encoded <- argument cmodule name env (ALit literal)
            test <- freshTemp
            -- fixnums and characters are canonical immediates, so identity
            -- decides; every boxed literal compares through its runtime helper
            -- and the freshly built pattern is released straight away.
            let boxedEquality helper = do
                    equal <- freshTemp
                    emit (equal <> " = call i64 @" <> helper <> "(i64 " <> scrutinee <> ", i64 " <> encoded <> ")")
                    emit ("call void @amb_dec(i64 " <> encoded <> ")")
                    emit (test <> " = icmp eq i64 " <> equal <> ", 258")
            case literal of
                LitInt n | not (isFixnum n) -> boxedEquality "amb_int_eq"
                LitFloat _ -> boxedEquality "amb_float_pattern_eq"
                LitString _ -> boxedEquality "amb_string_eq"
                _ -> emit (test <> " = icmp eq i64 " <> scrutinee <> ", " <> encoded)
            arm <- freshLabel "arm"
            next <- freshLabel "next"
            finish ("br i1 " <> test <> ", label %" <> arm <> ", label %" <> next)
            startBlock arm
            go env body
            startBlock next
            compileAlternatives env scrutinee rest

compileValue :: CModule -> Identifier -> Env -> Param -> LetVal -> Gen Text
compileValue cmodule name env param value = case value of
    LValArg arg -> argument cmodule name env arg
    LValCtor tag args -> do
        operands <- arguments cmodule name env args
        when (length operands /= ctorArity tag || ctorArity tag > 255 || ctorIndex tag < 0 || ctorIndex tag > 65535) $
            failWith (LLVMInvalidConstructorArity name tag (length operands))
        if ctorArity tag == 0
            then pure (Text.pack (show (ctorIndex tag * 256 + 2)))
            else do
                emit (result <> " = call i64 @amb_alloc_con(i16 " <> Text.pack (show (ctorIndex tag)) <> ", i8 " <> Text.pack (show (ctorArity tag)) <> ")")
                zipWithM_ (\index operand -> emit ("call void @amb_con_set(i64 " <> result <> ", i8 " <> Text.pack (show (index :: Int)) <> ", i64 " <> operand <> ")")) [0 ..] operands
                pure result
    LValReset source capacity -> do
        when (capacity < 0 || capacity > 255) (failWith (LLVMUnsupportedValue name value))
        operand <- lookupVar name env source
        emit (result <> " = call i64 @amb_reset(i64 " <> operand <> ", i8 " <> Text.pack (show capacity) <> ")")
        pure result
    LValReuse token tag args -> do
        operands <- arguments cmodule name env args
        when (length operands /= ctorArity tag || ctorArity tag > 255 || ctorIndex tag < 0 || ctorIndex tag > 65535) $
            failWith (LLVMInvalidConstructorArity name tag (length operands))
        tokenOperand <- lookupVar name env token
        emit (result <> " = call i64 @amb_reuse(i64 " <> tokenOperand <> ", i16 " <> Text.pack (show (ctorIndex tag)) <> ", i8 " <> Text.pack (show (ctorArity tag)) <> ")")
        zipWithM_ (\index operand -> emit ("call void @amb_con_set(i64 " <> result <> ", i8 " <> Text.pack (show (index :: Int)) <> ", i64 " <> operand <> ")")) [0 ..] operands
        pure result
    LValProj index source -> do
        operand <- lookupVar name env source
        emit (result <> " = call i64 @amb_con_get(i64 " <> operand <> ", i8 " <> Text.pack (show index) <> ")")
        pure result
    LValPrim (LPrimPure operation) args | Just helper <- primitiveHelper operation -> do
        operands <- arguments cmodule name env args
        emit (result <> " = call i64 @" <> helper <> "(" <> typed operands <> ")")
        pure result
    LValPrim (LPrimIO operation) args | Just helper <- effectHelper operation -> do
        operands <- arguments cmodule name env args
        emit (result <> " = call i64 @" <> helper <> "(" <> typed operands <> ")")
        pure result
    LValDirect target args -> do
        when (Map.notMember target (cmoduleDeclarations cmodule)) (failWith (LLVMUnknownGlobal name target))
        operands <- arguments cmodule name env args
        emit (result <> " = call fastcc i64 @" <> fastSymbol target <> "(" <> typed operands <> ")")
        pure result
    LValPap target args -> do
        declaration <- maybe (failWith (LLVMUnknownGlobal name target)) pure (Map.lookup target (cmoduleDeclarations cmodule))
        let arity = length (funParams declaration)
            count = length args
        when (arity == 0 || arity > 65535 || count >= arity) (failWith (LLVMUnsupportedValue name value))
        operands <- arguments cmodule name env args
        scratch <-
            if count == 0
                then pure "null"
                else do
                    identifier <- freshId
                    let slot = "%scratch" <> Text.pack (show identifier)
                    modify' (\state -> state{genPrologue = (slot <> " = alloca [" <> Text.pack (show count) <> " x i64], align 8") : genPrologue state})
                    forM_ (zip [0 :: Int ..] operands) $ \(index, operand) -> do
                        address <- freshTemp
                        emit (address <> " = getelementptr inbounds [" <> Text.pack (show count) <> " x i64], ptr " <> slot <> ", i64 0, i64 " <> Text.pack (show index))
                        emit ("store i64 " <> operand <> ", ptr " <> address)
                    pure slot
        emit (result <> " = call i64 @amb_alloc_pap(ptr @" <> fastSymbol target <> ", ptr @" <> slowSymbol target <> ", i16 " <> Text.pack (show arity) <> ", i16 " <> Text.pack (show count) <> ", ptr " <> scratch <> ")")
        pure result
    LValApp function args -> do
        when (null args) (failWith (LLVMUnsupportedValue name value))
        functionOperand <- lookupVar name env function
        operands <- arguments cmodule name env args
        let apply current [] _ = pure current
            apply current (operand : rest) isFirst = do
                target <- if null rest then pure result else freshTemp
                emit (target <> " = call i64 @amb_apply1(i64 " <> current <> ", i64 " <> operand <> ")")
                when (not isFirst) (emit ("call void @amb_dec(i64 " <> current <> ")"))
                apply target rest False
        apply functionOperand operands True
    _ -> failWith (LLVMUnsupportedValue name value)
  where
    result = varName (paramId param)

effectHelper :: PrimOp -> Maybe Text
effectHelper operation = case operation of
    IOPutStr -> Just "amb_io_putstr"
    IOPutStrLn -> Just "amb_io_putstrln"
    IOGetLine -> Just "amb_io_getline"
    IOReadFile -> Just "amb_io_readfile"
    IOWriteFile -> Just "amb_io_writefile"
    _ -> Nothing

primitiveHelper :: PrimOp -> Maybe Text
primitiveHelper operation = case operation of
    NatToInt -> Just "amb_nat_to_int"
    IntAdd -> Just "amb_int_add"
    IntSub -> Just "amb_int_sub"
    IntMul -> Just "amb_int_mul"
    IntNeg -> Just "amb_int_neg"
    IntDiv -> Just "amb_int_div"
    IntMod -> Just "amb_int_mod"
    IntPow -> Just "amb_int_pow"
    IntEq -> Just "amb_int_eq"
    IntNeq -> Just "amb_int_ne"
    IntLt -> Just "amb_int_lt"
    IntLe -> Just "amb_int_le"
    IntGt -> Just "amb_int_gt"
    IntGe -> Just "amb_int_ge"
    BoolEq -> Just "amb_bool_eq"
    CharEq -> Just "amb_char_eq"
    CharToInt -> Just "amb_char_to_int"
    IntToChar -> Just "amb_int_to_char"
    FloatAdd -> Just "amb_float_add"
    FloatSub -> Just "amb_float_sub"
    FloatMul -> Just "amb_float_mul"
    FloatDiv -> Just "amb_float_div"
    FloatNeg -> Just "amb_float_neg"
    FloatEq -> Just "amb_float_eq"
    FloatLt -> Just "amb_float_lt"
    FloatLe -> Just "amb_float_le"
    FloatGt -> Just "amb_float_gt"
    FloatGe -> Just "amb_float_ge"
    FloatSqrt -> Just "amb_float_sqrt"
    FloatSin -> Just "amb_float_sin"
    FloatCos -> Just "amb_float_cos"
    FloatExp -> Just "amb_float_exp"
    FloatLog -> Just "amb_float_log"
    IntToFloat -> Just "amb_int_to_float"
    FloatToInt -> Just "amb_float_to_int"
    FloatTruncate -> Just "amb_float_truncate"
    StringAppend -> Just "amb_string_append"
    StringLength -> Just "amb_string_length"
    StringEq -> Just "amb_string_eq"
    StringIndex -> Just "amb_string_index"
    StringSlice -> Just "amb_string_slice"
    ArrayNew -> Just "amb_array_new"
    ArrayLength -> Just "amb_array_length"
    ArrayGet -> Just "amb_array_get"
    ArraySet -> Just "amb_array_set"
    StringToList -> Just "amb_string_to_list"
    ListToString -> Just "amb_list_to_string"
    IntToString -> Just "amb_int_to_string"
    FloatToString -> Just "amb_float_to_string"
    CharToString -> Just "amb_char_to_string"
    _ -> Nothing
