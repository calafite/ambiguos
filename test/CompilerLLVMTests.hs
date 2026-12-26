{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-08
-- modified: 2026-12-25

module CompilerLLVMTests (testCompilerLLVM, testLLVMDriver, testLLVMHigherOrder, testLLVMFloats, testLLVMStrings, testLLVMIO, testLLVMArrays) where

import AST (Identifier (..), Literal (..), PrimOp (..))
import Compiler.Codegen.LLVM (LLVMError (..), mangleIdentifier, renderLLVM)
import Compiler.Driver (CompileOptions (..), CompileSummary (..), EmitTarget (..), compileFile)
import Compiler.LCNF
import Compiler.LCNF.Calls (prepareCalls)
import Compiler.LIR (LPrimOp (..))
import Control.Exception (finally)
import Control.Monad (when)
import Data.List (nub)
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text
import qualified Data.Text.IO as TextIO
import GHC.Float (castWord64ToDouble)
import Support (assert, floatLiteral)
import System.Directory (doesFileExist, findExecutable, removeFile)
import System.Environment (getEnvironment)
import System.Exit (ExitCode (..))
import System.Process (CreateProcess (..), proc, readCreateProcessWithExitCode)

var :: Int -> VarId
var = VarId

param :: Int -> Param
param n = Param (var n) RBoxed False

ident :: String -> Identifier
ident = Identifier . Text.pack

lit :: Integer -> Arg
lit = ALit . LitInt

local :: Int -> Arg
local = AVar . var

falseTag, trueTag, pairTag, nothingTag, justTag :: CtorTag
falseTag = CtorTag 0 (Identifier "False") 0 True
trueTag = CtorTag 1 (Identifier "True") 0 True
pairTag = CtorTag 0 (Identifier "Pair") 2 False
nothingTag = CtorTag 0 (Identifier "Nothing") 0 False
justTag = CtorTag 1 (Identifier "Just") 1 False

declaration :: String -> [Param] -> Code -> FunDecl
declaration name params body = FunDecl (ident name) params RBoxed body False Small 0

moduleOf :: [FunDecl] -> CModule
moduleOf declarations =
    CModule
        { cmoduleConstructors = Map.fromList [(ctorName t, t) | t <- [falseTag, trueTag, pairTag, nothingTag, justTag]]
        , cmoduleDeclarations = Map.fromList [(funName d, d) | d <- declarations]
        }

prim :: PrimOp -> [Arg] -> LetVal
prim op = LValPrim (LPrimPure op)

returning :: Int -> Code
returning = CReturn . local

baselineDeclarations :: [FunDecl]
baselineDeclarations =
    [ declaration "stringCase" [param 0] (CCase (var 0) [AltLit (LitString "ab") (CReturn (lit 1)), AltDefault (CReturn (lit 2))])
    , declaration "bigCase" [param 0] (CCase (var 0) [AltLit (LitInt 100000000000000000000) (CReturn (lit 1)), AltDefault (CReturn (lit 2))])
    , declaration "reuseCell" [param 0] (CLet (param 1) (LValReset (var 0) 2) (CLet (param 2) (LValReuse (var 1) pairTag [lit 1, lit 2]) (returning 2)))
    , declaration "borrowedPair" [Param (var 0) RBoxed True, Param (var 1) RBoxed True] (CLet (param 2) (prim IntAdd [local 0, local 1]) (returning 2))
    , declaration "counted" [param 0] (CInc (var 0) (CDec (var 0) (returning 0)))
    , declaration
        "addmul"
        [param 0, param 1]
        (CLet (param 2) (prim IntAdd [local 0, local 1]) (CLet (param 3) (prim IntMul [local 2, lit 3]) (returning 3)))
    , declaration "lessThan" [param 0, param 1] (CLet (param 2) (prim IntLt [local 0, local 1]) (returning 2))
    , declaration "mkPair" [param 0, param 1] (CLet (param 2) (LValCtor pairTag [local 0, local 1]) (returning 2))
    , declaration "fstOf" [param 0] (CCase (var 0) [AltCtor pairTag [var 1, var 2] (returning 1)])
    , declaration
        "unwrapOr"
        [param 0, param 1]
        (CCase (var 0) [AltCtor nothingTag [] (returning 1), AltCtor justTag [var 2] (returning 2)])
    , declaration "caller" [param 0] (CLet (param 1) (LValDirect (ident "addmul") [local 0, lit 1]) (returning 1))
    , declaration
        "fact"
        [param 0, param 1]
        ( CCase
            (var 0)
            [ AltLit (LitInt 0) (returning 1)
            , AltDefault
                ( CLet
                    (param 2)
                    (prim IntSub [local 0, lit 1])
                    ( CLet
                        (param 3)
                        (prim IntMul [local 1, local 0])
                        (CLet (param 4) (LValDirect (ident "fact") [local 2, local 3]) (returning 4))
                    )
                )
            ]
        )
    , declaration
        "sumTo"
        [param 0, param 1]
        ( CCase
            (var 0)
            [ AltLit (LitInt 0) (returning 1)
            , AltDefault
                ( CLet
                    (param 2)
                    (prim IntSub [local 0, lit 1])
                    ( CLet
                        (param 3)
                        (prim IntAdd [local 1, local 0])
                        (CLet (param 4) (LValDirect (ident "sumTo") [local 2, local 3]) (returning 4))
                    )
                )
            ]
        )
    , declaration
        "mixed"
        [param 0]
        ( CCase
            (var 0)
            [ AltCtor nothingTag [] (CReturn (lit 100))
            , AltLit (LitInt 7) (CReturn (lit 200))
            , AltLit (LitChar 'a') (CReturn (lit 300))
            , AltDefault (CReturn (lit 400))
            ]
        )
    , declaration
        "evenP"
        [param 0]
        ( CCase
            (var 0)
            [ AltLit (LitInt 0) (CLet (param 1) (LValCtor trueTag []) (returning 1))
            , AltDefault (CLet (param 2) (prim IntSub [local 0, lit 1]) (CLet (param 3) (LValDirect (ident "oddP") [local 2]) (returning 3)))
            ]
        )
    , declaration
        "oddP"
        [param 0]
        ( CCase
            (var 0)
            [ AltLit (LitInt 0) (CLet (param 1) (LValCtor falseTag []) (returning 1))
            , AltDefault (CLet (param 2) (prim IntSub [local 0, lit 1]) (CLet (param 3) (LValDirect (ident "evenP") [local 2]) (returning 3)))
            ]
        )
    ]

rendersTo :: [FunDecl] -> Either LLVMError Text.Text
rendersTo declarations = renderLLVM (moduleOf declarations)

rejected :: [FunDecl] -> LLVMError -> Bool
rejected declarations expected = rendersTo declarations == Left expected

testCompilerLLVM :: IO ()
testCompilerLLVM = do
    assert (mangleIdentifier (ident "foo") == "amb_foo") "plain identifiers keep their characters"
    assert (mangleIdentifier (ident "+") == "amb__2b") "operators are hex encoded"
    assert (mangleIdentifier (ident "\955") == "amb__ce_bb") "non-ASCII is encoded per UTF-8 byte"
    assert (mangleIdentifier (ident "1x") == "amb_1x") "a leading digit is safe behind the prefix"
    let samples = map ident ["a_b", "a5fb", "a_5fb", "a", "_", "", "a b", "a_20b", "n1", "1", "\955", "amb_a"]
    assert (length (nub (map mangleIdentifier samples)) == length samples) "mangling is injective on tricky names"

    prepared <- case prepareCalls (moduleOf baselineDeclarations) of
        Right result -> pure result
        Left failure -> fail ("baseline module fails call preparation: " ++ show failure)
    text <- case renderLLVM prepared of
        Right result -> pure result
        Left failure -> fail ("baseline module fails to render: " ++ show failure)
    assert (renderLLVM prepared == Right text) "rendering is deterministic"
    assert (not (any (`Text.isInfixOf` text) ["fromList", "VarId", "Param {", "CtorTag"])) "the IR has no derived Show noise"
    let slowEntryOf symbol = fst (Text.breakOn "\n}" (snd (Text.breakOn ("define i64 @" <> symbol <> "(ptr %pap") text)))
        borrowedSlow = slowEntryOf "amb_borrowedPair_clos"
        ownedSlow = slowEntryOf "amb_addmul_clos"
        before needle haystack other = Text.length (fst (Text.breakOn needle haystack)) < Text.length (fst (Text.breakOn other haystack))
    assert (not ("call void @amb_inc" `Text.isInfixOf` borrowedSlow) && "call void @amb_dec(i64 %arg)" `Text.isInfixOf` borrowedSlow) "a borrowed target takes no capture references and releases its consumed argument"
    assert (before "call fastcc" borrowedSlow "call void @amb_dec(i64 %arg)") "the consumed argument is released after the call"
    assert ("call void @amb_inc(i64 %a0)" `Text.isInfixOf` ownedSlow && not ("call void @amb_dec(i64 %arg)" `Text.isInfixOf` ownedSlow)) "an owned target takes capture references and keeps the argument"
    assert (before "call void @amb_inc(i64 %a0)" ownedSlow "call fastcc") "capture references are taken before the call"
    let countedBody = snd (Text.breakOn "define fastcc i64 @amb_counted_fast" text)
    assert (Text.length (fst (Text.breakOn "call void @amb_inc" countedBody)) < Text.length (fst (Text.breakOn "call void @amb_dec" countedBody))) "reference counts are emitted in source order"
    mapM_
        (\fragment -> assert (fragment `Text.isInfixOf` text) ("the IR contains " ++ Text.unpack fragment))
        [ "call i64 @amb_reset(i64 %v0, i8 2)"
        , "call i64 @amb_reuse(i64 %v1, i16 0, i8 2)"
        , "call void @amb_inc(i64 %v0)"
        , "call void @amb_dec(i64 %v0)"
        , "phi i64"
        , "musttail call fastcc"
        , "define fastcc i64 @amb_addmul_fast"
        , "define i64 @amb_addmul("
        , "call i64 @amb_alloc_con"
        , "call void @amb_con_set"
        , "call i64 @amb_con_get"
        , "call zeroext i16 @amb_value_tag"
        , "and i64"
        , "or i1"
        , "call i64 @amb_int_add"
        , "icmp eq i64"
        , "br i1"
        , "unreachable"
        ]

    assert
        ( case rendersTo [declaration "f" [param 0] (CLet (param 1) (LValPap (ident "g") []) (returning 1)), declaration "g" [] (CReturn (lit 1))] of
            Left (LLVMInvalidInput (_ : _)) -> True
            _ -> False
        )
        "a partial application of a zero-arity target is rejected"
    let literalCase literal = rendersTo [declaration "f" [param 0] (CCase (var 0) [AltLit literal (returning 0), AltDefault (returning 0)])]
        positions needle haystack = Text.length (fst (Text.breakOn needle haystack))
        comparesThenReleases ir helper operand =
            let call = "call i64 @" <> helper <> "(i64 %v0, i64 " <> operand <> ")"
                release = "call void @amb_dec(i64 " <> operand <> ")"
             in all (`Text.isInfixOf` ir) [call, release, "icmp eq i64 %t", ", 258"]
                    && positions call ir < positions release ir
                    && positions release ir < positions "br i1 %t" ir
    assert (either (const False) (\ir -> comparesThenReleases ir "amb_string_eq" "ptrtoint (ptr @.amb.str.0 to i64)") (literalCase (LitString "s"))) "a string case compares and releases its static pattern"
    assert (either (const False) (\ir -> comparesThenReleases ir "amb_float_pattern_eq" "ptrtoint (ptr @.amb.float.0 to i64)") (literalCase (floatLiteral 1.5))) "a float pattern compares and releases its static pattern"
    assert (either (const False) (not . (" = call i64 @amb_string_new" `Text.isInfixOf`)) (literalCase (LitString "s"))) "a static string pattern does not allocate"
    assert (either (const False) (not . (" = call i64 @amb_float_new" `Text.isInfixOf`)) (literalCase (floatLiteral 1.5))) "a static float pattern does not allocate"
    assert (either (const False) (not . ("amb_dec(i64 %v0)" `Text.isInfixOf`)) (literalCase (floatLiteral 1.5))) "the borrowed scrutinee is never released"
    let bigModule = rendersTo [declaration "f" [param 0] (CLet (param 1) (LValArg (lit (2 ^ (62 :: Int)))) (CLet (param 2) (LValArg (lit (-(2 ^ (63 :: Int))))) (returning 1)))]
    assert
        ( case bigModule of
            Right bigText ->
                all
                    (`Text.isInfixOf` bigText)
                    [ "@.amb.int.0 = private unnamed_addr constant [20 x i8] c\"\\2D\\39\\32\\32"
                    , "@.amb.int.1 = private unnamed_addr constant [19 x i8] c\"\\34\\36\\31\\31"
                    , "call i64 @amb_int_from_decimal(ptr @.amb.int.1, i64 19)"
                    , "call i64 @amb_int_from_decimal(ptr @.amb.int.0, i64 20)"
                    ]
                    && rendersTo [declaration "f" [param 0] (CLet (param 1) (LValArg (lit (2 ^ (62 :: Int)))) (CLet (param 2) (LValArg (lit (-(2 ^ (63 :: Int))))) (returning 1)))] == bigModule
            Left _ -> False
        )
        "big integer literals become a deterministic decimal pool"
    assert
        ( case rendersTo [declaration "f" [param 0] (CLet (param 1) (LValPrim (LPrimIO IOPure) [AErased]) (returning 1))] of
            Left (LLVMInvalidInput (_ : _)) -> True
            _ -> False
        )
        "a structural IO primitive is rejected"
    assert (rejected [declaration "f" [param 0] (CReturn (AGlobal (ident "g"))), declaration "g" [param 0] (returning 0)] (LLVMUnsupportedArgument (ident "f") (AGlobal (ident "g")))) "a first-class global is unsupported"
    assert
        ( case prepareCalls (moduleOf [declaration "f" [param 0] (CReturn (AGlobal (ident "g"))), declaration "g" [param 0] (returning 0)]) of
            Right prepared' -> case renderLLVM prepared' of
                Right ir -> all (`Text.isInfixOf` ir) ["call i64 @amb_alloc_pap", "ret i64"]
                Left _ -> False
            Left _ -> False
        )
        "a prepared first-class global renders as a partial application"
    assert
        ( case rendersTo [declaration "bad" [param 0] (returning 9)] of
            Left (LLVMInvalidInput (_ : _)) -> True
            _ -> False
        )
        "invalid input is rejected before emission"

    verifier <- findExecutable "opt"
    clang <- findExecutable "clang"
    assert (verifier /= Nothing && clang /= Nothing) "opt and clang are required for the native LLVM test"
    case (verifier, clang) of
        (Just optPath, Just clangPath) ->
            ( do
                TextIO.writeFile irPath text
                (verifyCode, verifyOut, verifyErr) <- readCreateProcessWithExitCode (proc optPath ["-passes=verify", "-disable-output", irPath]) ""
                assert (verifyCode == ExitSuccess) ("opt accepts the emitted IR: " ++ verifyOut ++ verifyErr)
                (buildCode, buildOut, buildErr) <-
                    readCreateProcessWithExitCode
                        (proc clangPath ["-DAMB_DEBUG", "-Irts", "test/llvm_baseline_harness.c", "rts/amb_rts.c", irPath, "-lm", "-o", binaryPath])
                        ""
                assert (buildCode == ExitSuccess) ("clang links the emitted IR: " ++ buildOut ++ buildErr)
                (runCode, runOut, runErr) <- readCreateProcessWithExitCode (proc binaryPath []) ""
                assert (runCode == ExitSuccess && "llvm baseline ok" `Text.isInfixOf` Text.pack runOut) ("the native program passes: " ++ runOut ++ runErr)
                testPartialLoopOpt optPath clangPath
                testZeroJumpJoin optPath
                testBatch5Primitives optPath
            )
                `finally` mapM_ removeIfPresent [irPath, binaryPath]
        _ -> pure ()
  where
    irPath = "/tmp/ambiguos-llvm-baseline.ll"
    binaryPath = "/tmp/ambiguos-llvm-baseline"
    removeIfPresent path = do
        exists <- doesFileExist path
        when exists (removeFile path)
    testBatch5Primitives optPath = do
        let batch5Src = "/tmp/ambiguos-batch5-primitives.amb"
            batch5Ll = "/tmp/ambiguos-batch5-primitives.ll"
            batch5Bin = "/tmp/ambiguos-batch5-primitives"
            batch5Program =
                Text.unlines
                    [ "import prelude"
                    , ""
                    , "buildNat :: Int -> Nat"
                    , "partial buildNat n"
                    , "    | primIntLe n 0 = Zero"
                    , "    | otherwise = Succ (buildNat (primIntSub n 1))"
                    , ""
                    , "main :: IO Unit"
                    , "main = do"
                    , "    line <- getLine"
                    , "    let n = primStringLength line"
                    , "    let nat = buildNat n"
                    , "    let b1 = primIntEq n 3"
                    , "    let b2 = primIntEq n 4"
                    , "    let c1 = primIntToChar (primIntAdd 62 n)"
                    , "    let c2 = primIntToChar (primIntAdd 63 n)"
                    , "    putStrLn (show (primNatToInt nat))"
                    , "    putStrLn (show (primBoolEq b1 True))"
                    , "    putStrLn (show (primBoolEq b1 b2))"
                    , "    putStrLn (show (b1 == True))"
                    , "    putStrLn (show (b1 /= b2))"
                    , "    putStrLn (show (primCharEq c1 'A'))"
                    , "    putStrLn (show (primCharEq c1 c2))"
                    , "    putStrLn (show (c1 == 'A'))"
                    , "    putStrLn (show (c1 /= c2))"
                    , "    putStrLn (show (primCharToInt c1))"
                    , "    putStrLn (show c1)"
                    , "    putStrLn (show nat)"
                    , "    putStrLn (show [b1, b2])"
                    , "    putStrLn (show [c1, c2])"
                    ]
            expectedOutput =
                unlines
                    [ "3"
                    , "True"
                    , "False"
                    , "True"
                    , "True"
                    , "True"
                    , "False"
                    , "True"
                    , "True"
                    , "65"
                    , "'A'"
                    , "Succ (Succ (Succ Zero))"
                    , "[True, False]"
                    , "['A', 'B']"
                    ]
        ( do
                TextIO.writeFile batch5Src batch5Program
                llvmResult <- compileFile (CompileOptions batch5Src (Just batch5Ll) EmitLLVM)
                assert (either (const False) (\summary -> summaryTarget summary == EmitLLVM) llvmResult) ("batch5 primitive program emits LLVM: " ++ show llvmResult)
                irText <- TextIO.readFile batch5Ll
                mapM_
                    (\helper -> assert (helper `Text.isInfixOf` irText) ("batch5 LLVM IR calls " ++ Text.unpack helper))
                    ["@amb_nat_to_int", "@amb_bool_eq", "@amb_char_eq", "@amb_char_to_int", "@amb_int_to_char"]
                (vCode, vOut, vErr) <- readCreateProcessWithExitCode (proc optPath ["-passes=verify", "-disable-output", batch5Ll]) ""
                assert (vCode == ExitSuccess) ("opt accepts batch5 LLVM IR: " ++ vOut ++ vErr)
                nativeResult <- compileFile (CompileOptions batch5Src (Just batch5Bin) EmitNative)
                assert (either (const False) (\summary -> summaryTarget summary == EmitNative) nativeResult) ("batch5 primitive program builds natively: " ++ show nativeResult)
                (rCode, rOut, rErr) <- readCreateProcessWithExitCode (proc batch5Bin []) "abc\n"
                assert (rCode == ExitSuccess) ("batch5 primitive program exits cleanly with no leaks: " ++ rErr)
                assert (rOut == expectedOutput) ("batch5 primitive program prints expected output, got: " ++ show rOut)
            )
            `finally` mapM_ removeIfPresent [batch5Src, batch5Ll, batch5Bin]
    testZeroJumpJoin optPath = do
        let deadJoinMod =
                moduleOf
                    [ declaration "deadJoin" [param 0] (CJoin (JoinId 0) [param 1] (returning 1) CUnreachable)
                    ]
            deadJoinLl = "/tmp/ambiguos-zero-jump-join.ll"
            driverDeadSrc = "/tmp/ambiguos-batch4-dead.amb"
            driverDeadBin = "/tmp/ambiguos-batch4-dead"
            driverDeadProgram =
                Text.unlines
                    [ "import prelude"
                    , ""
                    , "data Evidence :: Type where"
                    , "    MkEvidence :: Id Int 0 0 -> Evidence"
                    , ""
                    , "dead :: Void -> Int"
                    , "dead v = abort Int v"
                    , ""
                    , "useDead :: Bool -> Void -> Int"
                    , "useDead True v = dead v"
                    , "useDead False _ = 1"
                    , ""
                    , "main :: IO Unit"
                    , "main = primIOBind (primIOPure (MkEvidence (Refl Int 0))) (\\_ -> let xs = map Just (1 : 2 : []) in let f = useDead False in case xs of { Just a : _ -> primIOPutStrLn (primIntToString (primIntAdd a 1)); _ -> primIOPutStrLn \"bad\" })"
                    ]
        case renderLLVM deadJoinMod of
            Right ir -> do
                assert ("%v1 = add i64 0, 0" `Text.isInfixOf` ir && not ("phi i64" `Text.isInfixOf` ir)) "a zero-jump CJoin emits valid add i64 0, 0 instead of empty phi"
                TextIO.writeFile deadJoinLl ir
                (vCode, vOut, vErr) <- readCreateProcessWithExitCode (proc optPath ["-passes=verify", "-disable-output", deadJoinLl]) ""
                removeIfPresent deadJoinLl
                assert (vCode == ExitSuccess) ("opt accepts zero-jump CJoin IR: " ++ vOut ++ vErr)
            Left err -> assert False ("zero-jump CJoin failed to render: " ++ show err)
        ( do
                TextIO.writeFile driverDeadSrc driverDeadProgram
                built <- compileFile (CompileOptions driverDeadSrc (Just driverDeadBin) EmitNative)
                assert (either (const False) (\summary -> summaryTarget summary == EmitNative) built) ("batch4 driver program builds natively: " ++ show built)
                (rCode, rOut, rErr) <- readCreateProcessWithExitCode (proc driverDeadBin []) ""
                assert (rCode == ExitSuccess && rOut == "2\n") ("batch4 driver program runs cleanly: " ++ show (rCode, rOut, rErr))
            )
            `finally` mapM_ removeIfPresent [driverDeadSrc, driverDeadBin]
    testPartialLoopOpt optPath clangPath = do
        let mainBodyOf output = fst (Text.breakOn "\n}" (snd (Text.breakOn "@amb_main_fast(" (Text.pack output))))
            preservesLoop body =
                ("br label" `Text.isInfixOf` body || "call" `Text.isInfixOf` body)
                    && not ("ret i64 1" `Text.isInfixOf` body)
                    && not ("ret i64 3" `Text.isInfixOf` body)
                    && not ("unreachable" `Text.isInfixOf` body)
            loopModule =
                moduleOf
                    [ declaration "loop" [] (CTailCall (ident "loop") [])
                    , declaration
                        "main"
                        []
                        ( CLet
                            (param 0)
                            (LValDirect (ident "loop") [])
                            (CCase (var 0) [AltCtor trueTag [] (CReturn (lit 0)), AltCtor falseTag [] (CReturn (lit 1))])
                        )
                    ]
            loopIrPath = "/tmp/ambiguos-llvm-partial-loop.ll"
        loopIr <- either (\failure -> fail ("partial loop fails to render: " ++ show failure)) pure (renderLLVM loopModule)
        assert (not ("mustprogress" `Text.isInfixOf` loopIr) && not ("willreturn" `Text.isInfixOf` loopIr)) "rendered IR has no mustprogress or willreturn"
        assert ("define fastcc i64 @amb_loop_fast()" `Text.isInfixOf` loopIr && "define fastcc i64 @amb_main_fast()" `Text.isInfixOf` loopIr) "rendered IR defines loop and main"
        assert ("call fastcc i64 @amb_loop_fast()" `Text.isInfixOf` loopIr) "rendered main calls loop"
        ( do
                TextIO.writeFile loopIrPath loopIr
                (optCode, optOut, optErr) <- readCreateProcessWithExitCode (proc optPath ["-passes=default<O2>", "-S", loopIrPath]) ""
                assert (optCode == ExitSuccess) ("opt -O2 accepts the partial loop IR: " ++ optErr)
                (clangCode, clangOut, clangErr) <- readCreateProcessWithExitCode (proc clangPath ["-O2", "-S", "-emit-llvm", "-x", "ir", loopIrPath, "-o", "-"]) ""
                assert (clangCode == ExitSuccess) ("clang -O2 accepts the partial loop IR: " ++ clangErr)
                assert (preservesLoop (mainBodyOf optOut)) ("opt -O2 preserves diverging loop in main: " ++ optOut)
                assert (preservesLoop (mainBodyOf clangOut)) ("clang -O2 preserves diverging loop in main: " ++ clangOut)
            )
            `finally` removeIfPresent loopIrPath
        let driverLoopSrcPath = "/tmp/ambiguos-llvm-partial-loop-driver.amb"
            driverLoopIrPath = "/tmp/ambiguos-llvm-partial-loop-driver.ll"
            driverLoopProgram =
                Text.unlines
                    [ "data Bool :: Type where"
                    , "    False :: Bool"
                    , "    True :: Bool"
                    , ""
                    , "class Inhabited a where"
                    , "    default :: a"
                    , ""
                    , "instance Inhabited Bool where"
                    , "    default = False"
                    , ""
                    , "partial loop :: Bool"
                    , "loop = loop"
                    , ""
                    , "main :: Int"
                    , "main = let x = loop in if x then 0 else 1"
                    ]
        ( do
                TextIO.writeFile driverLoopSrcPath driverLoopProgram
                compiled <- compileFile (CompileOptions driverLoopSrcPath (Just driverLoopIrPath) EmitLLVM)
                assert (either (const False) (const True) compiled) ("driver partial loop compiles without error: " ++ show compiled)
                driverLoopIr <- TextIO.readFile driverLoopIrPath
                assert (not ("mustprogress" `Text.isInfixOf` driverLoopIr) && not ("willreturn" `Text.isInfixOf` driverLoopIr)) "driver partial loop IR has no mustprogress or willreturn"
                (optCode, optOut, optErr) <- readCreateProcessWithExitCode (proc optPath ["-passes=default<O2>", "-S", driverLoopIrPath]) ""
                assert (optCode == ExitSuccess) ("opt -O2 accepts the driver partial loop IR: " ++ optErr)
                assert (preservesLoop (mainBodyOf optOut)) ("opt -O2 preserves diverging loop in driver main: " ++ optOut)
            )
            `finally` mapM_ removeIfPresent [driverLoopSrcPath, driverLoopIrPath]

-- | the driver path on a tiny prelude-free program, checked natively.
testLLVMDriver :: IO ()
testLLVMDriver = do
    let source = "/tmp/ambiguos-llvm-driver.amb"
        defaultOutput = "/tmp/ambiguos-llvm-driver.ll"
        explicitOutput = "/tmp/ambiguos-llvm-driver-explicit.ll"
        binary = "/tmp/ambiguos-llvm-driver-bin"
        cleanup path = doesFileExist path >>= \exists -> when exists (removeFile path)
        foldSource = "/tmp/ambiguos-llvm-fold.amb"
        foldOutput = "/tmp/ambiguos-llvm-fold.ll"
        temporaries = [source, defaultOutput, explicitOutput, binary, foldSource, foldOutput]
    ( do
            TextIO.writeFile source (Text.unlines ["data Bool :: Type where", "    False :: Bool", "    True :: Bool", "", "helper :: Int -> Int", "helper x = x", "", "identity :: Int -> Int", "identity x = helper x + helper x", "", "main :: Int", "main = identity 21"])
            explicit <- compileFile (CompileOptions source (Just explicitOutput) EmitLLVM)
            defaulted <- compileFile (CompileOptions source Nothing EmitLLVM)
            text <- TextIO.readFile explicitOutput
            defaultText <- TextIO.readFile defaultOutput
            assert
                ( case (explicit, defaulted) of
                    (Right e, Right d) ->
                        summaryOutput e == Just explicitOutput
                            && summaryOutput d == Just defaultOutput
                            && summaryTarget e == EmitLLVM
                            && summaryDefinitionCount e == 3
                            && summaryDefinitionCount d == 3
                    _ -> False
                )
                "the LLVM driver reports its output and its three retained definitions"
            assert (text == defaultText) "the explicit and default outputs are identical"
            mapM_
                (\fragment -> assert (fragment `Text.isInfixOf` text) ("the driver IR contains " ++ Text.unpack fragment))
                ["define fastcc i64 @amb_main_fast", "define i64 @amb_main()", "i64 43", "call void @amb_inc", "call void @amb_dec"]
            assert (not (any (`Text.isInfixOf` text) ["fromList", "VarId", "Param {"])) "the driver IR has no derived Show noise"
            TextIO.writeFile foldSource (Text.unlines ["data Bool :: Type where", "    False :: Bool", "    True :: Bool", "", "main :: Int", "main = (40 + 2) * 3"])
            folded <- compileFile (CompileOptions foldSource (Just foldOutput) EmitLLVM)
            foldedText <- either (const (pure Text.empty)) (const (TextIO.readFile foldOutput)) folded
            let mainBody = fst (Text.breakOn "\n}" (snd (Text.breakOn "define fastcc i64 @amb_main_fast" foldedText)))
            assert ("ret i64 253" `Text.isInfixOf` mainBody && not ("call i64 @amb_int_" `Text.isInfixOf` mainBody)) "constant arithmetic in main is folded away"
            verifier <- findExecutable "opt"
            clang <- findExecutable "clang"
            assert (verifier /= Nothing && clang /= Nothing) "opt and clang are required for the native LLVM driver test"
            case (verifier, clang) of
                (Just optPath, Just clangPath) -> do
                    (verifyCode, verifyOut, verifyErr) <- readCreateProcessWithExitCode (proc optPath ["-passes=verify", "-disable-output", explicitOutput]) ""
                    assert (verifyCode == ExitSuccess) ("opt accepts the driver IR: " ++ verifyOut ++ verifyErr)
                    (buildCode, buildOut, buildErr) <-
                        readCreateProcessWithExitCode (proc clangPath ["-DAMB_DEBUG", "-Irts", "test/llvm_driver_harness.c", "rts/amb_rts.c", explicitOutput, "-lm", "-o", binary]) ""
                    assert (buildCode == ExitSuccess) ("clang links the driver IR: " ++ buildOut ++ buildErr)
                    (runCode, runOut, runErr) <- readCreateProcessWithExitCode (proc binary []) ""
                    assert (runCode == ExitSuccess && "llvm driver ok" `Text.isInfixOf` Text.pack runOut) ("the native driver program passes: " ++ runOut ++ runErr)
                _ -> pure ()
        )
        `finally` mapM_ cleanup temporaries

higherOrderDeclarations :: [FunDecl]
higherOrderDeclarations =
    [ declaration "add2" [param 0, param 1] (CLet (param 2) (prim IntAdd [local 0, local 1]) (returning 2))
    , declaration
        "add3"
        [param 0, param 1, param 2]
        (CLet (param 3) (prim IntAdd [local 0, local 1]) (CLet (param 4) (prim IntAdd [local 3, local 2]) (returning 4)))
    , declaration "mkAdd" [param 0] (CLet (param 1) (LValPap (ident "add2") [local 0]) (returning 1))
    , declaration "mkAdd3" [param 0] (CLet (param 1) (LValPap (ident "add3") []) (returning 1))
    , declaration "mkAddRef" [param 0] (CLet (param 1) (LValPap (ident "mkAdd") []) (returning 1))
    , declaration "applyOnce" [param 0, param 1] (CLet (param 2) (LValApp (var 0) [local 1]) (returning 2))
    , declaration "applyTwo" [param 0, param 1, param 2] (CLet (param 3) (LValApp (var 0) [local 1, local 2]) (returning 3))
    ]

-- | partial applications and generic application, executed natively.
testLLVMHigherOrder :: IO ()
testLLVMHigherOrder = do
    text <- case prepareCalls (moduleOf higherOrderDeclarations) >>= \prepared -> Right prepared of
        Right prepared -> either (\failure -> fail ("higher-order module fails to render: " ++ show failure)) pure (renderLLVM prepared)
        Left failure -> fail ("higher-order module fails call preparation: " ++ show failure)
    mapM_
        (\fragment -> assert (fragment `Text.isInfixOf` text) ("the higher-order IR contains " ++ Text.unpack fragment))
        ["@amb_add3_clos", "define i64 @amb_add2_clos(ptr %pap, i64 %arg)", "call i64 @amb_alloc_pap", "call i64 @amb_apply1", "call void @amb_dec", "entry:\n  %scratch", "alloca [1 x i64]", "call i64 @amb_pap_extend"]
    assert
        (rejected [declaration "f" [param 0] (CLet (param 1) (LValApp (var 0) []) (returning 1))] (LLVMUnsupportedValue (ident "f") (LValApp (var 0) [])))
        "an empty generic application is rejected"
    assert
        ( case rendersTo [declaration "f" [param 0] (CLet (param 1) (LValPap (ident "add2") [local 0, local 0]) (returning 1)), declaration "add2" [param 0, param 1] (returning 0)] of
            Left (LLVMInvalidInput (_ : _)) -> True
            _ -> False
        )
        "a saturated partial application is rejected"
    assert
        ( case rendersTo [declaration "f" [param 0] (CLet (param 1) (LValPap (ident "missing") []) (returning 1))] of
            Left (LLVMInvalidInput (_ : _)) -> True
            _ -> False
        )
        "an unknown partial application target is rejected"
    verifier <- findExecutable "opt"
    clang <- findExecutable "clang"
    assert (verifier /= Nothing && clang /= Nothing) "opt and clang are required for the higher-order LLVM test"
    let irPath = "/tmp/ambiguos-llvm-higher-order.ll"
        binaryPath = "/tmp/ambiguos-llvm-higher-order"
        cleanup path = doesFileExist path >>= \exists -> when exists (removeFile path)
    case (verifier, clang) of
        (Just optPath, Just clangPath) ->
            ( do
                TextIO.writeFile irPath text
                (verifyCode, verifyOut, verifyErr) <- readCreateProcessWithExitCode (proc optPath ["-passes=verify", "-disable-output", irPath]) ""
                assert (verifyCode == ExitSuccess) ("opt accepts the higher-order IR: " ++ verifyOut ++ verifyErr)
                (buildCode, buildOut, buildErr) <-
                    readCreateProcessWithExitCode (proc clangPath ["-DAMB_DEBUG", "-Irts", "test/llvm_higher_order_harness.c", "rts/amb_rts.c", irPath, "-lm", "-o", binaryPath]) ""
                assert (buildCode == ExitSuccess) ("clang links the higher-order IR: " ++ buildOut ++ buildErr)
                (runCode, runOut, runErr) <- readCreateProcessWithExitCode (proc binaryPath []) ""
                assert (runCode == ExitSuccess && "llvm higher-order ok" `Text.isInfixOf` Text.pack runOut) ("the higher-order program passes: " ++ runOut ++ runErr)
            )
                `finally` mapM_ cleanup [irPath, binaryPath]
        _ -> pure ()

floatDeclarations :: [FunDecl]
floatDeclarations =
    [ declaration "fCase" [param 0] (CCase (var 0) [AltLit (floatLiteral 1.5) (CReturn (lit 1)), AltLit (floatLiteral 0.0) (CReturn (lit 2)), AltDefault (CReturn (lit 4))])
    , declaration "fLit" [param 0] (CLet (param 1) (LValArg (ALit (floatLiteral 1.5))) (returning 1))
    , declaration "fAgain" [param 0] (CLet (param 1) (LValArg (ALit (floatLiteral 1.5))) (returning 1))
    , declaration "fNegZero" [param 0] (CLet (param 1) (LValArg (ALit (floatLiteral (-0.0)))) (returning 1))
    , declaration "fNan" [param 0] (CLet (param 1) (LValArg (ALit (floatLiteral (castWord64ToDouble 0x7FF8000000000000)))) (returning 1))
    , declaration "fInf" [param 0] (CLet (param 1) (LValArg (ALit (floatLiteral (castWord64ToDouble 0x7FF0000000000000)))) (returning 1))
    , declaration "fAdd" [param 0, param 1] (CLet (param 2) (prim FloatAdd [local 0, local 1]) (returning 2))
    , declaration "fMul" [param 0, param 1] (CLet (param 2) (prim FloatMul [local 0, local 1]) (returning 2))
    , declaration "fNeg" [param 0] (CLet (param 1) (prim FloatNeg [local 0]) (returning 1))
    , declaration "fSqrt" [param 0] (CLet (param 1) (prim FloatSqrt [local 0]) (returning 1))
    , declaration "fLt" [param 0, param 1] (CLet (param 2) (prim FloatLt [local 0, local 1]) (returning 2))
    , declaration "fEq" [param 0, param 1] (CLet (param 2) (prim FloatEq [local 0, local 1]) (returning 2))
    , declaration "fToInt" [param 0] (CLet (param 1) (prim FloatToInt [local 0]) (returning 1))
    , declaration "fTrunc" [param 0] (CLet (param 1) (prim FloatTruncate [local 0]) (returning 1))
    , declaration "fFromInt" [param 0] (CLet (param 1) (prim IntToFloat [local 0]) (returning 1))
    ]

-- | boxed floats through LLVM, executed natively.
testLLVMFloats :: IO ()
testLLVMFloats = do
    text <- either (\failure -> fail ("float module fails to render: " ++ show failure)) pure (rendersTo floatDeclarations)
    mapM_
        (\fragment -> assert (fragment `Text.isInfixOf` text) ("the float IR contains " ++ Text.unpack fragment))
        [ floatObject 0 "0x0000000000000000"
        , floatObject 1 "0x3FF8000000000000"
        , floatObject 2 "0x7FF0000000000000"
        , floatObject 3 "0x7FF8000000000000"
        , floatObject 4 "0x8000000000000000"
        , "call i64 @amb_float_add"
        , "call i64 @amb_float_sqrt"
        , "call i64 @amb_float_to_int"
        , "call i64 @amb_float_truncate"
        , "call i64 @amb_int_to_float"
        , "call i64 @amb_float_lt"
        , "call i64 @amb_float_eq(i64 %v0"
        ]
    assert (functionBody "fLit" text == ["entry:", "  ret i64 ptrtoint (ptr @.amb.float.1 to i64)"]) "a float literal is a static operand"
    assert (functionBody "fNegZero" text == ["entry:", "  ret i64 ptrtoint (ptr @.amb.float.4 to i64)"]) "negative zero is its own static object"
    assert (functionBody "fAgain" text == functionBody "fLit" text && Text.count "@.amb.float.1 = private constant" text == 1) "a repeated float literal shares one object"
    verifier <- findExecutable "opt"
    clang <- findExecutable "clang"
    assert (verifier /= Nothing && clang /= Nothing) "opt and clang are required for the native float test"
    let irPath = "/tmp/ambiguos-llvm-float.ll"
        binaryPath = "/tmp/ambiguos-llvm-float"
        cleanup path = doesFileExist path >>= \exists -> when exists (removeFile path)
    case (verifier, clang) of
        (Just optPath, Just clangPath) ->
            ( do
                TextIO.writeFile irPath text
                (verifyCode, verifyOut, verifyErr) <- readCreateProcessWithExitCode (proc optPath ["-passes=verify", "-disable-output", irPath]) ""
                assert (verifyCode == ExitSuccess) ("opt accepts the float IR: " ++ verifyOut ++ verifyErr)
                (buildCode, buildOut, buildErr) <-
                    readCreateProcessWithExitCode (proc clangPath ["-DAMB_DEBUG", "-Irts", "test/llvm_float_harness.c", "rts/amb_rts.c", irPath, "-lm", "-o", binaryPath]) ""
                assert (buildCode == ExitSuccess) ("clang links the float IR: " ++ buildOut ++ buildErr)
                (runCode, runOut, runErr) <- readCreateProcessWithExitCode (proc binaryPath []) ""
                assert (runCode == ExitSuccess && "llvm float ok" `Text.isInfixOf` Text.pack runOut) ("the native float program passes: " ++ runOut ++ runErr)
            )
                `finally` mapM_ cleanup [irPath, binaryPath]
        _ -> pure ()

nilTag, consTag :: CtorTag
nilTag = CtorTag 0 (Identifier "[]") 0 False
consTag = CtorTag 1 (Identifier ":") 2 False

stringDeclarations :: [FunDecl]
stringDeclarations =
    [ declaration "sAscii" [param 0] (CLet (param 1) (LValArg (ALit (LitString "hello"))) (returning 1))
    , declaration "sAsciiAgain" [param 0] (CLet (param 1) (LValArg (ALit (LitString "hello"))) (returning 1))
    , declaration "sUni" [param 0] (CLet (param 1) (LValArg (ALit (LitString "h\233llo\128512"))) (returning 1))
    , declaration "sEmpty" [param 0] (CLet (param 1) (LValArg (ALit (LitString ""))) (returning 1))
    , declaration "sAppend" [param 0, param 1] (CLet (param 2) (prim StringAppend [local 0, local 1]) (returning 2))
    , declaration "sLen" [param 0] (CLet (param 1) (prim StringLength [local 0]) (returning 1))
    , declaration "sEq" [param 0, param 1] (CLet (param 2) (prim StringEq [local 0, local 1]) (returning 2))
    , declaration "sIndex" [param 0, param 1] (CLet (param 2) (prim StringIndex [local 0, local 1]) (returning 2))
    , declaration "sSlice" [param 0, param 1] (CLet (param 2) (prim StringSlice [local 0, local 1]) (returning 2))
    , declaration "sToList" [param 0] (CLet (param 1) (prim StringToList [local 0]) (returning 1))
    , declaration "sFromList" [param 0] (CLet (param 1) (prim ListToString [local 0]) (returning 1))
    , declaration "sInt" [param 0] (CLet (param 1) (prim IntToString [local 0]) (returning 1))
    , declaration "sFloat" [param 0] (CLet (param 1) (prim FloatToString [local 0]) (returning 1))
    , declaration "sChar" [param 0] (CLet (param 1) (prim CharToString [local 0]) (returning 1))
    , declaration "sTail" [param 0] (CCase (var 0) [AltCtor nilTag [] (returning 0), AltCtor consTag [var 1, var 2] (returning 2)])
    ]

-- | UTF-8 strings through LLVM, executed natively.
testLLVMStrings :: IO ()
testLLVMStrings = do
    let stringModule = (moduleOf stringDeclarations){cmoduleConstructors = Map.fromList [(ctorName t, t) | t <- [nilTag, consTag]]}
    text <- either (\failure -> fail ("string module fails to render: " ++ show failure)) pure (renderLLVM stringModule)
    assert (renderLLVM stringModule == Right text) "string rendering is deterministic"
    mapM_
        (\fragment -> assert (fragment `Text.isInfixOf` text) ("the string IR contains " ++ Text.unpack fragment))
        [ "@.amb.str.data.0 = private unnamed_addr constant [5 x i8] c\"\\68\\65\\6C\\6C\\6F\""
        , "@.amb.str.data.1 = private unnamed_addr constant [10 x i8] c\"\\68\\C3\\A9\\6C\\6C\\6F\\F0\\9F\\98\\80\""
        , "@.amb.str.0 = private constant { i32, i16, i8, i8, i64, i64, ptr, ptr } { i32 -1, i16 1, i8 4, i8 0, i64 5, i64 5, ptr @.amb.str.data.0, ptr null }, align 8"
        , "@.amb.str.1 = private constant { i32, i16, i8, i8, i64, i64, ptr, ptr } { i32 -1, i16 1, i8 4, i8 0, i64 10, i64 6, ptr @.amb.str.data.1, ptr null }, align 8"
        , "call i64 @amb_string_append"
        , "call i64 @amb_string_slice"
        , "call i64 @amb_list_to_string"
        , "call i64 @amb_char_to_string"
        , "call i64 @amb_con_get"
        ]
    assert (not ("[0 x i8]" `Text.isInfixOf` text) && not ("call i64 @amb_string_new(ptr @.amb.str" `Text.isInfixOf` text)) "no empty string object and no string allocation for literals"
    assert (functionBody "sAscii" text == ["entry:", "  ret i64 ptrtoint (ptr @.amb.str.0 to i64)"]) "an ASCII literal is a static operand"
    assert (functionBody "sUni" text == ["entry:", "  ret i64 ptrtoint (ptr @.amb.str.1 to i64)"]) "a Unicode literal is a static operand"
    assert (functionBody "sEmpty" text == ["entry:", "  ret i64 2"]) "the empty string is the immediate empty list"
    assert (functionBody "sAsciiAgain" text == functionBody "sAscii" text && Text.count "@.amb.str.0 = private constant" text == 1) "a repeated string literal shares one object"
    verifier <- findExecutable "opt"
    clang <- findExecutable "clang"
    assert (verifier /= Nothing && clang /= Nothing) "opt and clang are required for the native string test"
    let irPath = "/tmp/ambiguos-llvm-string.ll"
        binaryPath = "/tmp/ambiguos-llvm-string"
        cleanup path = doesFileExist path >>= \exists -> when exists (removeFile path)
    case (verifier, clang) of
        (Just optPath, Just clangPath) ->
            ( do
                TextIO.writeFile irPath text
                (verifyCode, verifyOut, verifyErr) <- readCreateProcessWithExitCode (proc optPath ["-passes=verify", "-disable-output", irPath]) ""
                assert (verifyCode == ExitSuccess) ("opt accepts the string IR: " ++ verifyOut ++ verifyErr)
                (buildCode, buildOut, buildErr) <-
                    readCreateProcessWithExitCode (proc clangPath ["-DAMB_DEBUG", "-Irts", "test/llvm_string_harness.c", "rts/amb_rts.c", irPath, "-lm", "-o", binaryPath]) ""
                assert (buildCode == ExitSuccess) ("clang links the string IR: " ++ buildOut ++ buildErr)
                (runCode, runOut, runErr) <- readCreateProcessWithExitCode (proc binaryPath []) ""
                assert (runCode == ExitSuccess && "llvm string ok" `Text.isInfixOf` Text.pack runOut) ("the native string program passes: " ++ runOut ++ runErr)
            )
                `finally` mapM_ cleanup [irPath, binaryPath]
        _ -> pure ()

-- | effects through the full pipeline: real programs, real stdin and stdout.
testLLVMIO :: IO ()
testLLVMIO = do
    verifier <- findExecutable "opt"
    clang <- findExecutable "clang"
    assert (verifier /= Nothing && clang /= Nothing) "opt and clang are required for the native IO test"
    let prelude =
            [ "data Bool :: Type where"
            , "    False :: Bool"
            , "    True :: Bool"
            , ""
            , "otherwise = True"
            , ""
            , "data Unit :: Type where"
            , "    Unit :: Unit"
            , ""
            , "data List a = [] | (:) a (List a)"
            , ""
            , "type String = List Char"
            , ""
            , "infixl 1 >> >>="
            , "infixr 5 <>"
            , ""
            , "(>>=) :: IO a -> (a -> IO b) -> IO b"
            , "(>>=) = primIOBind"
            , ""
            , "(>>) :: IO a -> IO b -> IO b"
            , "(>>) first second = primIOBind first (\\ignored -> second)"
            , ""
            , "putStr :: String -> IO Unit"
            , "putStr = primIOPutStr"
            , ""
            , "putStrLn :: String -> IO Unit"
            , "putStrLn = primIOPutStrLn"
            , ""
            , "getLine :: IO String"
            , "getLine = primIOGetLine"
            , ""
            , "class Show a where"
            , "    show :: a -> String"
            , ""
            , "instance Show Int where"
            , "    show = primIntToString"
            , ""
            , "class Eq a where"
            , "    (==) :: a -> a -> Bool"
            , ""
            , "instance Eq Int where"
            , "    (==) = primIntEq"
            , ""
            , "class Semigroup a where"
            , "    (<>) :: a -> a -> a"
            , ""
            , "instance Semigroup String where"
            , "    (<>) = primStringAppend"
            , ""
            ]
        source =
            [ "fibonacci :: Int -> Int"
            , "partial fibonacci n"
            , "  | n == 0 = 0"
            , "  | n == 1 = 1"
            , "  | otherwise = fibonacci (n - 1) + fibonacci (n - 2)"
            , ""
            , "fibOf5 = \"Fibonacci of 5: \" <> show (fibonacci 5)"
            , "fibOf2 = \"Fibonacci of 2: \" <> show (fibonacci 2)"
            , ""
            , "sumList :: List Int -> Int"
            , "sumList [] = 0"
            , "sumList (x : xs) = x + sumList xs"
            , ""
            , "mapInc :: List Int -> List Int"
            , "mapInc [] = []"
            , "mapInc (x : xs) = (x + 1) : mapInc xs"
            , ""
            , "filterNonZero :: List Int -> List Int"
            , "filterNonZero [] = []"
            , "filterNonZero (x : xs)"
            , "  | primIntEq x 0 = filterNonZero xs"
            , "  | otherwise = x : filterNonZero xs"
            , ""
            , "data Tree = Leaf | Node Int Tree Tree"
            , ""
            , "updateTree :: Int -> Int -> Tree -> Tree"
            , "updateTree target replacement Leaf = Leaf"
            , "updateTree target replacement (Node key left right)"
            , "  | primIntEq target key = Node replacement left right"
            , "  | otherwise = Node key (updateTree target replacement left) right"
            , ""
            , "sumTree :: Tree -> Int"
            , "sumTree Leaf = 0"
            , "sumTree (Node key left right) = key + sumTree left + sumTree right"
            , ""
            , "same :: Eq a => a -> a -> Bool"
            , "same x y = x == y"
            , ""
            , "boolInt :: Bool -> Int"
            , "boolInt True = 1"
            , "boolInt False = 0"
            , ""
            , "say :: Int -> IO Unit"
            , "say n = primIOPutStrLn (primIntToString n)"
            , ""
            , "main :: IO Unit"
            , "main = do"
            , "  putStrLn \"hello from ambiguos\""
            , "  say (sumList (mapInc [1, 2, 3, 4]))"
            , "  say (4611686018427387903 + 1)"
            , "  say (4611686018427387903 * 4611686018427387903)"
            , "  say (primIntPow 2 200)"
            , "  say 100000000000000000000000000000000000000001"
            , "  say (boolInt (same 42 42))"
            , "  say (sumList (filterNonZero [0, 1, 0, 2]))"
            , "  say (sumTree (updateTree 2 9 (Node 0 (Node 2 Leaf Leaf) Leaf)))"
            , "  putStrLn fibOf2"
            , "  putStrLn fibOf5"
            , "  line <- getLine"
            , "  putStr \"got: \""
            , "  putStrLn line"
            ]
        program = Text.unlines (prelude ++ source)
        base = "/tmp/ambiguos-llvm-io"
        tinyBase = "/tmp/ambiguos-native-default"
        files = [base ++ suffix | suffix <- [".amb", "", "-files.ll"]] ++ [tinyBase ++ ".amb", tinyBase]
        cleanup path = doesFileExist path >>= \exists -> when exists (removeFile path)
        tiny = Text.unlines (prelude ++ ["main :: IO Unit", "main = primIOPutStrLn \"default path\""])
        execute name binaryPath input expected = do
            _ <- run name input expected (proc binaryPath [])
            pure ()
        executeReuse binaryPath input expected = do
            environment <- getEnvironment
            let without keys = [(key, value) | (key, value) <- environment, key `notElem` keys]
                reuseKeys = ["AMB_RTS_REPORT_REUSE", "AMB_RTS_FORCE_SHARE"]
            normalErr <- run "io" input expected ((proc binaryPath []){env = Just (("AMB_RTS_REPORT_REUSE", "1") : without reuseKeys)})
            assert
                ("reuse hits=" `Text.isInfixOf` Text.pack normalErr && not ("reuse hits=0 " `Text.isInfixOf` Text.pack normalErr))
                ("the list program reuses blocks in place: " ++ normalErr)
            sharedErr <- run "io with reuse disabled" input expected ((proc binaryPath []){env = Just (("AMB_RTS_REPORT_REUSE", "1") : ("AMB_RTS_FORCE_SHARE", "1") : without reuseKeys)})
            assert
                ("reuse hits=0 " `Text.isInfixOf` Text.pack sharedErr && not ("misses=0\n" `Text.isInfixOf` Text.pack sharedErr))
                ("forced sharing allocates instead: " ++ sharedErr)
        run name input expected process = do
            (runCode, runOut, runErr) <- readCreateProcessWithExitCode process input
            assert (runCode == ExitSuccess) ("the " ++ name ++ " executable exits cleanly with no leaked objects: " ++ runErr)
            assert (runOut == expected) ("the " ++ name ++ " executable prints " ++ show expected ++ " but printed " ++ show runOut)
            pure runErr
        fileModule =
            moduleOf
                [ declaration "readIt" [param 0, param 1] (CLet (param 2) (LValPrim (LPrimIO IOReadFile) [local 0, local 1]) (returning 2))
                , declaration "writeIt" [param 0, param 1, param 2] (CLet (param 3) (LValPrim (LPrimIO IOWriteFile) [local 0, local 1, local 2]) (returning 3))
                ]
    case (verifier, clang) of
        (Just optPath, Just _) ->
            ( do
                TextIO.writeFile (base ++ ".amb") program
                built <- compileFile (CompileOptions (base ++ ".amb") (Just base) EmitNative)
                assert (either (const False) (\summary -> summaryTarget summary == EmitNative && summaryOutput summary == Just base) built) ("the IO program builds a native executable: " ++ show built)
                executeReuse base "typed line\r\nignored\n" "hello from ambiguos\n14\n4611686018427387904\n21267647932558653957237540927630737409\n1606938044258990275541962092341162602522202993782792835301376\n100000000000000000000000000000000000000001\n1\n3\n9\nFibonacci of 2: 1\nFibonacci of 5: 5\ngot: typed line\n"
                TextIO.writeFile (tinyBase ++ ".amb") tiny
                defaulted <- compileFile (CompileOptions (tinyBase ++ ".amb") Nothing EmitNative)
                assert (either (const False) ((== Just tinyBase) . summaryOutput) defaulted) ("the default output drops the extension: " ++ show defaulted)
                execute "default" tinyBase "" "default path\n"
                fileText <- either (\failure -> fail ("file module fails to render: " ++ show failure)) pure (renderLLVM fileModule)
                assert (all (`Text.isInfixOf` fileText) ["call i64 @amb_io_readfile", "call i64 @amb_io_writefile"]) "the file effects call the runtime helpers"
                TextIO.writeFile (base ++ "-files.ll") fileText
                (verifyCode, verifyOut, verifyErr) <- readCreateProcessWithExitCode (proc optPath ["-passes=verify", "-disable-output", base ++ "-files.ll"]) ""
                assert (verifyCode == ExitSuccess) ("opt accepts the file-effect IR: " ++ verifyOut ++ verifyErr)
            )
                `finally` mapM_ cleanup files
        _ -> pure ()

-- | the instructions of a function's fast entry, without its block label noise.
functionBody :: String -> Text.Text -> [Text.Text]
functionBody name text =
    takeWhile (/= "}") (drop 1 (dropWhile (not . Text.isPrefixOf ("define fastcc i64 @amb_" <> Text.pack name <> "_fast(")) (Text.lines text)))

floatObject :: Int -> Text.Text -> Text.Text
floatObject index bits = "@.amb.float." <> Text.pack (show index) <> " = private constant { i32, i16, i8, i8, double } { i32 -1, i16 0, i8 2, i8 0, double " <> bits <> " }, align 8"

{- | arrays through LLVM: runtime helper calls and real native programs whose
shared and unique updates must leave no live objects.
-}
testLLVMArrays :: IO ()
testLLVMArrays = do
    let arrayModule =
            moduleOf
                [ declaration "make" [param 0] (CLet (param 1) (prim ArrayNew [lit 3, local 0]) (returning 1))
                , declaration "size" [param 0] (CLet (param 1) (prim ArrayLength [local 0]) (returning 1))
                , declaration "fetch" [param 0] (CLet (param 1) (prim ArrayGet [local 0, lit 1]) (returning 1))
                , declaration "store" [param 0, param 1] (CLet (param 2) (prim ArraySet [local 0, lit 1, local 1]) (returning 2))
                ]
    text <- either (\failure -> fail ("array module fails to render: " ++ show failure)) pure (renderLLVM arrayModule)
    mapM_
        (\fragment -> assert (fragment `Text.isInfixOf` text) ("the array IR contains " ++ Text.unpack fragment))
        [ "declare i64 @amb_array_new(i64, i64)"
        , "declare i64 @amb_array_get(i64, i64)"
        , "declare i64 @amb_array_length(i64)"
        , "declare i64 @amb_array_set(i64, i64, i64)"
        , "call i64 @amb_array_new(i64 7, i64 %v0)"
        , "call i64 @amb_array_length(i64 %v0)"
        , "call i64 @amb_array_get(i64 %v0, i64 3)"
        , "call i64 @amb_array_set(i64 %v0, i64 3, i64 %v1)"
        ]
    verifier <- findExecutable "opt"
    clang <- findExecutable "clang"
    assert (verifier /= Nothing && clang /= Nothing) "opt and clang are required for the native array test"
    let program =
            Text.unlines
                [ "data Bool :: Type where"
                , "    False :: Bool"
                , "    True :: Bool"
                , ""
                , "data Unit :: Type where"
                , "    Unit :: Unit"
                , ""
                , "data List a = [] | (:) a (List a)"
                , ""
                , "say :: Int -> IO Unit"
                , "say n = primIOPutStrLn (primIntToString n)"
                , ""
                , "andThen :: IO Unit -> IO Unit -> IO Unit"
                , "andThen first second = primIOBind first (\\ignored -> second)"
                , ""
                , "len :: List Int -> Int"
                , "len [] = 0"
                , "len (x : rest) = primIntAdd 1 (len rest)"
                , ""
                , "unique :: Int"
                , "unique = primArrayGet (primArraySet (primArrayNew 3 1) 1 9) 1"
                , ""
                , "shared :: Int"
                , "shared = let xs = primArrayNew 3 1 in let ys = primArraySet xs 1 9 in primIntAdd (primIntMul (primArrayGet xs 1) 100) (primIntAdd (primArrayGet ys 1) (primIntMul (primArrayLength ys) 1000))"
                , ""
                , "oldList :: Int"
                , "oldList = len (primArrayGet (primArraySet (primArrayNew 2 (1 : 2 : [])) 0 (7 : [])) 1)"
                , ""
                , "newList :: Int"
                , "newList = len (primArrayGet (primArraySet (primArrayNew 2 (1 : 2 : [])) 0 (7 : [])) 0)"
                , ""
                , "main :: IO Unit"
                , "main = andThen (say unique) (andThen (say shared) (andThen (say oldList) (say newList)))"
                ]
        base = "/tmp/ambiguos-llvm-arrays"
        cleanup path = doesFileExist path >>= \exists -> when exists (removeFile path)
    case (verifier, clang) of
        (Just _, Just _) ->
            ( do
                TextIO.writeFile (base ++ ".amb") program
                built <- compileFile (CompileOptions (base ++ ".amb") (Just base) EmitNative)
                assert (either (const False) (\summary -> summaryTarget summary == EmitNative) built) ("the array program builds a native executable: " ++ show built)
                (runCode, runOut, runErr) <- readCreateProcessWithExitCode (proc base []) ""
                assert (runCode == ExitSuccess) ("the array executable exits cleanly with no leaked objects: " ++ runErr)
                assert (runOut == "9\n3109\n2\n1\n") ("the array executable prints its updates: " ++ show runOut)
            )
                `finally` mapM_ cleanup [base ++ ".amb", base]
        _ -> pure ()
