{-# LANGUAGE OverloadedStrings #-}

module CompilerTests (testCompiler) where

import Compiler.Driver
    ( CompileError (..)
    , CompileOptions (..)
    , CompileSummary (..)
    , EmitTarget (..)
    , emitTargetName
    , parseCompileOptions
    , prepareCompilation
    )
import qualified Data.Text as Text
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
    assert (map emitTargetName [EmitLIR, EmitLCNF, EmitLLVM] == ["LIR", "LCNF", "LLVM"]) "target names"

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
