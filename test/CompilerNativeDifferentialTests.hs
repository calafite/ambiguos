{-# LANGUAGE OverloadedStrings #-}

module CompilerNativeDifferentialTests (testCompilerNativeDifferential) where

import AST (Expression (..), Identifier (..), Literal (..))
import Compiler.Codegen.LLVM (renderLLVM)
import Compiler.LCNF.Calls (prepareCalls)
import Compiler.LCNF.ClosureConvert (closureConvert)
import Compiler.LCNF.Eval (CValue (..), evalLCNF)
import Compiler.LCNF.Lower (lowerLIR)
import Compiler.LCNF.Reachable (retainReachable)
import Compiler.LIR.Erase (eraseContext)
import Compiler.LIR.Eval (LValue (..), evalModule)
import Control.Exception (finally)
import Control.Monad (when)
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text
import qualified Data.Text.IO as TextIO
import Evaluation (normalize)
import qualified Module
import Support (assert)
import System.Directory (doesFileExist, findExecutable, removeFile)
import System.Exit (ExitCode (..))
import System.Process (proc, readCreateProcessWithExitCode)
import Text.Read (readMaybe)
import TypeChecker (Context (..), emptyContext)

-- This is the first permanent four-stage native gate. It deliberately uses
-- allocation-free scalar code until ownership insertion can prove leak freedom
-- for source-level closures and constructors.
testCompilerNativeDifferential :: IO ()
testCompilerNativeDifferential =
    (do
        TextIO.writeFile sourcePath source
        loaded <- Module.loadModuleWithGoals emptyContext sourcePath
        context <- case loaded of
            Right (result, []) -> pure result
            other -> fail ("native differential frontend failed: " ++ show other)

        let mainName = Identifier "main"
            surface = do
                expression <- maybe (Left "main is absent") Right (Map.lookup mainName (contextValues context))
                case normalize (contextEnv context) expression of
                    Literal (LitInt value) -> Right value
                    value -> Left ("NbE returned " ++ show value)

        lir <- either (fail . ("native differential erasure failed: " ++) . show) pure (eraseContext context)
        let lirValue = case evalModule lir mainName of
                Right (LValLit (LitInt value)) -> Right value
                other -> Left ("LIR returned " ++ show other)
        lowered <- either (fail . ("native differential lowering failed: " ++) . show) pure (lowerLIR lir)
        closed <- either (fail . ("native differential closure conversion failed: " ++) . show) pure (closureConvert lowered)
        prepared <- either (fail . ("native differential call preparation failed: " ++) . show) pure (prepareCalls closed)
        let lcnfValue = case evalLCNF prepared mainName [] of
                Right (CValLit (LitInt value)) -> Right value
                other -> Left ("LCNF returned " ++ show other)
        reachable <- either (fail . ("native differential reachability failed: " ++) . show) pure (retainReachable [mainName] prepared)
        llvm <- either (fail . ("native differential LLVM failed: " ++) . show) pure (renderLLVM reachable)
        TextIO.writeFile llvmPath llvm

        opt <- requireTool "opt"
        clang <- requireTool "clang"
        (verifyCode, verifyOut, verifyErr) <-
            readCreateProcessWithExitCode (proc opt ["-passes=verify", "-disable-output", llvmPath]) ""
        assert (verifyCode == ExitSuccess) ("native differential LLVM verifies: " ++ verifyOut ++ verifyErr)
        (buildCode, buildOut, buildErr) <-
            readCreateProcessWithExitCode
                (proc clang ["-DAMB_DEBUG", "-Irts", "test/native_differential_harness.c", "rts/amb_rts.c", llvmPath, "-lm", "-o", binaryPath])
                ""
        assert (buildCode == ExitSuccess) ("native differential executable links: " ++ buildOut ++ buildErr)
        (runCode, runOut, runErr) <- readCreateProcessWithExitCode (proc binaryPath []) ""
        let nativeValue = maybe (Left ("native returned " ++ show runOut)) Right (readMaybe (Text.unpack (Text.strip (Text.pack runOut))))
            observations = [surface, lirValue, lcnfValue, nativeValue]
        assert (runCode == ExitSuccess) ("native differential executable succeeds: " ++ runOut ++ runErr)
        assert (observations == replicate 4 (Right 26)) ("NbE, LIR, LCNF and native agree: " ++ show observations)
    )
        `finally` mapM_ removeIfPresent [sourcePath, llvmPath, binaryPath]
  where
    sourcePath = "/tmp/ambiguos-native-differential.amb"
    llvmPath = "/tmp/ambiguos-native-differential.ll"
    binaryPath = "/tmp/ambiguos-native-differential"
    source =
        Text.unlines
            [ "data Bool :: Type where"
            , "    False :: Bool"
            , "    True :: Bool"
            , ""
            , "step :: Int -> Int"
            , "step x = primIntAdd (primIntMul x 3) 5"
            , ""
            , "main :: Int"
            , "main = step 7"
            ]
    removeIfPresent path = doesFileExist path >>= \exists -> when exists (removeFile path)
    requireTool name = do
        found <- findExecutable name
        maybe (fail (name ++ " is required for native differential tests")) pure found
