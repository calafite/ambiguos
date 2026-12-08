{-# LANGUAGE OverloadedStrings #-}

module CompilerTests (testCompiler) where

import Compiler.Driver
    ( CompileError (..)
    , CompileOptions (..)
    , CompileSummary (..)
    , EmitTarget (..)
    , compileFile
    , emitTargetName
    , parseCompileOptions
    , prepareCompilation
    )
import qualified Data.Text as Text
import qualified Data.Text.IO as TextIO
import System.Directory (doesFileExist, removeFile)
import Support (assert)

testCompiler :: IO ()
testCompiler = do
    assert (parseCompileOptions ["prelude.amb"] == Right (CompileOptions "prelude.amb" Nothing EmitLLVM)) "default options"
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
    assert (map emitTargetName [EmitLIR, EmitLCNF, EmitClosedLCNF, EmitLLVM] == ["LIR", "LCNF", "closed LCNF", "LLVM"]) "target names"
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

    let temporary = "/tmp/ambiguos-driver-test.lir"
        cleanup path = doesFileExist path >>= \exists -> if exists then removeFile path else pure ()
    cleanup temporary
    emitted <- compileFile (CompileOptions "prelude.amb" (Just temporary) EmitLIR)
    exists <- doesFileExist temporary
    contents <- if exists then TextIO.readFile temporary else pure Text.empty
    assert
        ( case emitted of
            Right summary ->
                summaryOutput summary == Just temporary && summaryTarget summary == EmitLIR && summaryDefinitionCount summary > 0
            Left _ -> False
        )
        "compileFile writes prelude LIR"
    assert
        ( exists
            && all (`Text.isInfixOf` contents) ["constructors:", "decl not =", "con True tag=1 arity=0"]
            && not (any (`Text.isInfixOf` contents) ["fromList", "LVar", "Identifier {"])
        )
        "the LIR artifact is readable text"
    cleanup temporary

    let defaultSource = "/tmp/ambiguos-driver-default.amb"
        defaultOutput = "/tmp/ambiguos-driver-default.lir"
    cleanup defaultOutput
    TextIO.writeFile defaultSource "import prelude\n\nanswer :: Int\nanswer = 42\n"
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

    let unavailable = "/tmp/ambiguos-driver-unavailable.out"
    cleanup unavailable
    llvm <- compileFile (CompileOptions "prelude.amb" (Just unavailable) EmitLLVM)
    unavailableExists <- doesFileExist unavailable
    assert (llvm == Left (CompileBackendUnavailable EmitLLVM)) "the LLVM stage is unavailable"
    assert (not unavailableExists) "unavailable targets write nothing"

    let lcnfOutput = "/tmp/ambiguos-driver-test.lcnf"
    cleanup lcnfOutput
    lcnf <- compileFile (CompileOptions "prelude.amb" (Just lcnfOutput) EmitLCNF)
    lcnfContents <- doesFileExist lcnfOutput >>= \present -> if present then TextIO.readFile lcnfOutput else pure Text.empty
    assert
        ( case lcnf of
            Right summary -> summaryOutput summary == Just lcnfOutput && summaryTarget summary == EmitLCNF && summaryDefinitionCount summary == 270
            Left _ -> False
        )
        "compileFile writes prelude LCNF"
    assert
        ( all (`Text.isInfixOf` lcnfContents) ["constructors:", "fun not(", "join j", "case %"]
            && not (any (`Text.isInfixOf` lcnfContents) ["fromList", "VarId", "Param {"])
        )
        "the LCNF artifact is readable text"
    cleanup lcnfOutput

    let lcnfSource = "/tmp/ambiguos-driver-default-lcnf.amb"
        lcnfDefault = "/tmp/ambiguos-driver-default-lcnf.lcnf"
    cleanup lcnfDefault
    TextIO.writeFile lcnfSource "import prelude\n\nanswer :: Int\nanswer = 42\n"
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
    closed <- compileFile (CompileOptions "prelude.amb" (Just closedOutput) EmitClosedLCNF)
    closedContents <- doesFileExist closedOutput >>= \present -> if present then TextIO.readFile closedOutput else pure Text.empty
    closedAgain <- compileFile (CompileOptions "prelude.amb" (Just closedOutput) EmitClosedLCNF)
    closedRepeat <- TextIO.readFile closedOutput
    assert
        ( case closed of
            Right summary -> summaryOutput summary == Just closedOutput && summaryTarget summary == EmitClosedLCNF && summaryDefinitionCount summary == 429
            Left _ -> False
        )
        "compileFile writes closed prelude LCNF"
    assert
        ( not (Text.null closedContents)
            && all (`Text.isInfixOf` closedContents) ["constructors:", "_lam_", "pap @"]
            && not (any (`Text.isInfixOf` closedContents) ["closure (", "fromList", "VarId", "Param {"])
            && closedAgain == closed
            && closedRepeat == closedContents
        )
        "the closed LCNF artifact is deterministic text without closures"
    cleanup closedOutput

    let closedSource = "/tmp/ambiguos-driver-default-closed.amb"
        closedDefault = "/tmp/ambiguos-driver-default-closed.closed.lcnf"
    cleanup closedDefault
    TextIO.writeFile closedSource "import prelude\n\nanswer :: Int\nanswer = 42\n"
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

    unwritable <- compileFile (CompileOptions "prelude.amb" (Just "/tmp/ambiguos-no-such-dir-m1/out.lir") EmitLIR)
    assert
        ( case unwritable of
            Left (CompileWriteError _ _) -> True
            _ -> False
        )
        "an unwritable output is a structured error"
