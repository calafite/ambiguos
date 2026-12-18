{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-07
-- modified: 2026-12-18
module CompilerTests (testCompiler) where

import AST (Identifier (..))
import Compiler.Driver (
    CompileError (..),
    CompileOptions (..),
    CompileSummary (..),
    EmitTarget (..),
    compileFile,
    emitTargetName,
    parseCompileOptions,
    prepareCompilation,
 )
import Compiler.LCNF.Reachable (ReachabilityError (..))
import Control.Exception (bracket)
import qualified Data.Text as Text
import qualified Data.Text.IO as TextIO
import Support (assert)
import System.Directory (doesFileExist, getTemporaryDirectory, removeFile)
import System.Exit (ExitCode (..))
import System.IO (hClose, openTempFile)
import System.Process (proc, readCreateProcessWithExitCode)

{- | verifies compiler option handling and output behavior.
compile failures remain explicit assertions and artifacts are cleaned up.
-}
testCompiler :: IO ()
testCompiler = do
    assert (parseCompileOptions ["prelude.amb"] == Right (CompileOptions "prelude.amb" Nothing EmitNative)) "default options"
    assert
        (parseCompileOptions ["--emit-lir", "a.amb"] == Right (CompileOptions "a.amb" Nothing EmitLIR))
        "emit flag before input"
    assert
        (parseCompileOptions ["a.amb", "--emit-lcnf"] == Right (CompileOptions "a.amb" Nothing EmitLCNF))
        "emit flag after input"
    assert
        (parseCompileOptions ["a.amb", "--emit-ll"] == Right (CompileOptions "a.amb" Nothing EmitLLVM))
        "explicit LLVM target"
    assert
        (parseCompileOptions ["-o", "out.ll", "a.amb", "--emit-ll"] == Right (CompileOptions "a.amb" (Just "out.ll") EmitLLVM))
        "-o before input"
    assert
        (parseCompileOptions ["a.amb", "--emit-lir", "-o", "out"] == Right (CompileOptions "a.amb" (Just "out") EmitLIR))
        "-o after input"

    let rejectedWith arguments fragment = case parseCompileOptions arguments of
            Left message -> Text.isInfixOf fragment message
            Right _ -> False
        rejected arguments = either (const True) (const False) (parseCompileOptions arguments)
    assert (rejectedWith [] "missing input") "no input rejected"
    assert (rejected ["a.amb", "b.amb"]) "two inputs rejected"
    assert (rejectedWith ["a.amb", "--bogus"] "unknown option") "unknown option rejected"
    assert (rejectedWith ["a.amb", "-o"] "missing path") "missing -o path rejected"
    assert (rejectedWith ["a.amb", "-o", "--emit-lir"] "missing path") "-o does not consume an option"
    assert (rejectedWith ["a.amb", "-o", "x", "-o", "y"] "duplicate -o") "duplicate -o rejected"
    assert (rejectedWith ["a.amb", "--emit-ll", "--emit-ll"] "emit flag") "duplicate emit rejected"
    assert (rejectedWith ["a.amb", "--emit-lir", "--emit-lcnf"] "emit flag") "conflicting emit rejected"
    assert (map emitTargetName [EmitLIR, EmitLCNF, EmitClosedLCNF, EmitLLVM, EmitNative] == ["LIR", "LCNF", "closed LCNF", "LLVM", "native executable"]) "target names"
    assert (parseCompileOptions ["a.amb", "--emit-exe"] == Right (CompileOptions "a.amb" Nothing EmitNative)) "native emit flag"
    assert
        (parseCompileOptions ["a.amb", "--emit-closed-lcnf"] == Right (CompileOptions "a.amb" Nothing EmitClosedLCNF))
        "closed LCNF emit flag"

    prepared <- prepareCompilation (CompileOptions "prelude.amb" Nothing EmitLLVM)
    assert
        ( case prepared of
            Right summary ->
                summaryInput summary == "prelude.amb"
                    && summaryOutput summary == Nothing
                    && summaryTarget summary == EmitLLVM
                    && summaryDefinitionCount summary > 0
            Left _ -> False
        )
        "prelude prepares"
    missing <- prepareCompilation (CompileOptions "/tmp/ambiguos-m0-missing.amb" Nothing EmitLLVM)
    assert
        ( case missing of
            Left (CompileModuleError _) -> True
            _ -> False
        )
        "missing file is a module error"

    let stageSource = "/tmp/ambiguos-driver-stage.amb"
        temporary = "/tmp/ambiguos-driver-test.lir"
        cleanup path = doesFileExist path >>= \exists -> if exists then removeFile path else pure ()
        stageText =
            Text.unlines
                [ "data Bool :: Type where"
                , "    False :: Bool"
                , "    True :: Bool"
                , ""
                , "apply :: (Int -> Int) -> Int -> Int"
                , "apply f x = f x"
                , ""
                , "answer :: Int"
                , "answer = apply (\\x -> x) 42"
                ]
    TextIO.writeFile stageSource stageText
    cleanup temporary
    emitted <- compileFile (CompileOptions stageSource (Just temporary) EmitLIR)
    exists <- doesFileExist temporary
    contents <- if exists then TextIO.readFile temporary else pure Text.empty
    assert
        ( case emitted of
            Right summary ->
                summaryOutput summary == Just temporary && summaryTarget summary == EmitLIR && summaryDefinitionCount summary == 60
            Left _ -> False
        )
        "compileFile writes LIR"
    assert
        ( exists
            && all (`Text.isInfixOf` contents) ["constructors:", "decl apply [dicts=0] =", "decl answer [dicts=0] ="]
            && not (any (`Text.isInfixOf` contents) ["fromList", "LVar", "Identifier {"])
        )
        "the LIR artifact is readable text"
    cleanup temporary

    let defaultSource = "/tmp/ambiguos-driver-default.amb"
        defaultOutput = "/tmp/ambiguos-driver-default.lir"
    cleanup defaultOutput
    TextIO.writeFile defaultSource stageText
    defaulted <- compileFile (CompileOptions defaultSource Nothing EmitLIR)
    defaultExists <- doesFileExist defaultOutput
    assert
        ( case defaulted of
            Right summary -> summaryOutput summary == Just defaultOutput && defaultExists
            Left _ -> False
        )
        "the default output replaces the extension with .lir"
    cleanup defaultOutput
    cleanup defaultSource

    let noMain = "/tmp/ambiguos-driver-no-main.ll"
    cleanup noMain
    llvm <- compileFile (CompileOptions stageSource (Just noMain) EmitLLVM)
    noMainExists <- doesFileExist noMain
    assert (llvm == Left (CompileReachabilityError (ReachabilityUnknownRoot (Identifier "main")))) "a program without main fails reachability"
    assert (not noMainExists) "a failed LLVM compile writes nothing"

    let nativeOutput = "/tmp/ambiguos-driver-no-main-exe"
    cleanup nativeOutput
    noMainNative <- compileFile (CompileOptions stageSource (Just nativeOutput) EmitNative)
    assert (noMainNative == Left (CompileInvalidMainType Nothing)) "a native build without main fails structurally"

    let pureMain = "/tmp/ambiguos-driver-pure-main.amb"
        pureOutput = "/tmp/ambiguos-driver-pure-main.ll"
    cleanup pureOutput
    TextIO.writeFile pureMain (Text.unlines ["data Bool :: Type where", "    False :: Bool", "    True :: Bool", "", "main :: Int", "main = 42"])
    pureNative <- compileFile (CompileOptions pureMain (Just nativeOutput) EmitNative)
    nativeExists <- doesFileExist nativeOutput
    assert (case pureNative of Left (CompileInvalidMainType (Just _)) -> True; _ -> False) "a pure main is not a native entry point"
    assert (not nativeExists) "a rejected native build writes nothing"
    pureLLVM <- compileFile (CompileOptions pureMain (Just pureOutput) EmitLLVM)
    assert (either (const False) ((== EmitLLVM) . summaryTarget) pureLLVM) "a pure main still compiles to LLVM"
    let missingPath = "/tmp/ambiguos-no-such-dir-native/out"
    missingDirectory <- compileFile (CompileOptions pureMain (Just missingPath) EmitNative)
    assert (missingDirectory == Left (CompileWriteError missingPath "the output directory does not exist")) "a missing output directory is rejected before the main type"
    overwrite <- compileFile (CompileOptions pureMain (Just pureMain) EmitNative)
    assert (overwrite == Left (CompileWriteError pureMain "the output would overwrite the input file")) "the input file is never the native output"
    stillThere <- TextIO.readFile pureMain
    assert (not (Text.null stillThere)) "a rejected overwrite leaves the input intact"
    cleanup pureOutput
    cleanup pureMain

    let lcnfOutput = "/tmp/ambiguos-driver-test.lcnf"
    cleanup lcnfOutput
    lcnf <- compileFile (CompileOptions stageSource (Just lcnfOutput) EmitLCNF)
    lcnfContents <- doesFileExist lcnfOutput >>= \present -> if present then TextIO.readFile lcnfOutput else pure Text.empty
    assert
        ( case lcnf of
            Right summary -> summaryOutput summary == Just lcnfOutput && summaryTarget summary == EmitLCNF && summaryDefinitionCount summary == 60
            Left _ -> False
        )
        "compileFile writes LCNF"
    assert
        ( all (`Text.isInfixOf` lcnfContents) ["constructors:", "fun apply(", "fun answer(", "closure ("]
            && not (any (`Text.isInfixOf` lcnfContents) ["fromList", "VarId", "Param {"])
        )
        "the LCNF artifact is readable text"
    cleanup lcnfOutput

    let lcnfSource = "/tmp/ambiguos-driver-default-lcnf.amb"
        lcnfDefault = "/tmp/ambiguos-driver-default-lcnf.lcnf"
    cleanup lcnfDefault
    TextIO.writeFile lcnfSource stageText
    lcnfDefaulted <- compileFile (CompileOptions lcnfSource Nothing EmitLCNF)
    lcnfDefaultExists <- doesFileExist lcnfDefault
    assert
        ( case lcnfDefaulted of
            Right summary -> summaryOutput summary == Just lcnfDefault && lcnfDefaultExists
            Left _ -> False
        )
        "the default LCNF output replaces the extension with .lcnf"
    cleanup lcnfDefault
    cleanup lcnfSource

    let closedOutput = "/tmp/ambiguos-driver-test.closed.lcnf"
    cleanup closedOutput
    closed <- compileFile (CompileOptions stageSource (Just closedOutput) EmitClosedLCNF)
    closedContents <- doesFileExist closedOutput >>= \present -> if present then TextIO.readFile closedOutput else pure Text.empty
    closedAgain <- compileFile (CompileOptions stageSource (Just closedOutput) EmitClosedLCNF)
    closedRepeat <- TextIO.readFile closedOutput
    assert
        ( case closed of
            Right summary -> summaryOutput summary == Just closedOutput && summaryTarget summary == EmitClosedLCNF && summaryDefinitionCount summary == 64
            Left _ -> False
        )
        "compileFile writes closed LCNF"
    assert
        ( not (Text.null closedContents)
            && all (`Text.isInfixOf` closedContents) ["constructors:", "_lam_", "apply %", "tailcall @"]
            && not (any (`Text.isInfixOf` closedContents) ["closure (", "fromList", "VarId", "Param {"])
            && closedAgain == closed
            && closedRepeat == closedContents
        )
        "the closed LCNF artifact is deterministic text without closures"
    cleanup closedOutput

    let closedSource = "/tmp/ambiguos-driver-default-closed.amb"
        closedDefault = "/tmp/ambiguos-driver-default-closed.closed.lcnf"
    cleanup closedDefault
    TextIO.writeFile closedSource stageText
    closedDefaulted <- compileFile (CompileOptions closedSource Nothing EmitClosedLCNF)
    closedDefaultExists <- doesFileExist closedDefault
    assert
        ( case closedDefaulted of
            Right summary -> summaryOutput summary == Just closedDefault && closedDefaultExists
            Left _ -> False
        )
        "the default closed LCNF output uses .closed.lcnf"
    cleanup closedDefault
    cleanup closedSource
    cleanup stageSource

    unwritable <- compileFile (CompileOptions "prelude.amb" (Just "/tmp/ambiguos-no-such-dir-m1/out.lir") EmitLIR)
    assert
        ( case unwritable of
            Left (CompileWriteError _ _) -> True
            _ -> False
        )
        "an unwritable output is a structured error"
    testNativeConstructorFixture

{- | compiles and runs the constructor-slot smoke fixture once.
the executable must report the expected marker and exit successfully.
-}
testNativeConstructorFixture :: IO ()
testNativeConstructorFixture = bracket acquireOutput cleanupOutput runFixture
  where
    {-\| allocates a unique path for the native executable.
    the placeholder is removed so the compiler creates the output itself.
    -}
    acquireOutput :: IO FilePath
    acquireOutput = do
        temporaryDirectory <- getTemporaryDirectory
        (outputPath, handle) <- openTempFile temporaryDirectory "ambiguos-constructor-slot-"
        hClose handle
        removeFile outputPath
        pure outputPath

    {-\| removes the generated executable if compilation created it.
    cleanup is safe after both successful and failed compilation.
    -}
    cleanupOutput :: FilePath -> IO ()
    cleanupOutput outputPath = do
        exists <- doesFileExist outputPath
        if exists then removeFile outputPath else pure ()

    {-\| compiles and runs the smoke fixture at the allocated path.
    both the reported output target and executable result are checked.
    -}
    runFixture :: FilePath -> IO ()
    runFixture outputPath = do
        compilation <- compileFile (CompileOptions "test/fixtures/ConstructorSlots.amb" (Just outputPath) EmitNative)
        case compilation of
            Right summary -> do
                assert
                    (summaryOutput summary == Just outputPath && summaryTarget summary == EmitNative && summaryDefinitionCount summary > 0)
                    "the constructor-slot fixture compiles as a native executable"
                (exitCode, output, errors) <- readCreateProcessWithExitCode (proc outputPath []) ""
                assert
                    (exitCode == ExitSuccess && output == "constructor-slot-ok\n" && null errors)
                    ("the constructor-slot executable reports success: " ++ output ++ errors)
            Left failure -> assert False ("the constructor-slot fixture compiles: " ++ show failure)
