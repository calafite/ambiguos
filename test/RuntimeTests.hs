module RuntimeTests (testRuntimeABI) where

import Control.Exception (finally)
import Control.Monad (when)
import System.Directory (doesFileExist, findExecutable, removeFile)
import System.Environment (getEnvironment)
import System.Exit (ExitCode (..))
import System.Process (CreateProcess (..), proc, readCreateProcessWithExitCode)
import Support (assert)

plainBinary, sanitizedBinary :: FilePath
plainBinary = "/tmp/ambiguos-runtime-abi-test"
sanitizedBinary = "/tmp/ambiguos-runtime-abi-asan"

compileArguments :: [String] -> FilePath -> [String]
compileArguments extra output =
    ["-std=c99", "-Wall", "-Wextra", "-Werror", "-pedantic", "-DAMB_DEBUG"]
        ++ extra
        ++ ["-Irts", "test/runtime_abi_test.c", "rts/amb_rts.c", "-lm", "-o", output]

-- | Compiles the C ABI fixture with clang and runs it; a second build with
-- the sanitizers is only compiled, since sanitizer binaries do not fit the
-- suite's virtual-memory cap.
testRuntimeABI :: IO ()
testRuntimeABI = do
    clang <- findExecutable "clang"
    assert (clang /= Nothing) "clang is required to test the runtime ABI"
    case clang of
        Nothing -> pure ()
        Just compiler ->
            (do
                (plainCode, plainOut, plainErr) <- readCreateProcessWithExitCode (proc compiler (compileArguments [] plainBinary)) ""
                assert (plainCode == ExitSuccess) ("runtime ABI fixture compiles: " ++ plainOut ++ plainErr)
                (runCode, runOut, runErr) <- readCreateProcessWithExitCode (proc plainBinary []) ""
                assert (runCode == ExitSuccess) ("runtime ABI fixture passes: " ++ runOut ++ runErr)
                environment <- getEnvironment
                (sharedCode, sharedOut, sharedErr) <-
                    readCreateProcessWithExitCode ((proc plainBinary []){env = Just (("AMB_RTS_FORCE_SHARE", "1") : environment)}) ""
                assert (sharedCode == ExitSuccess) ("runtime ABI fixture passes with reuse disabled: " ++ sharedOut ++ sharedErr)
                (sanitizeCode, sanitizeOut, sanitizeErr) <-
                    readCreateProcessWithExitCode
                        (proc compiler (compileArguments ["-fsanitize=address,undefined", "-fno-omit-frame-pointer"] sanitizedBinary))
                        ""
                assert (sanitizeCode == ExitSuccess) ("runtime ABI fixture compiles with sanitizers: " ++ sanitizeOut ++ sanitizeErr)
            )
                `finally` mapM_ removeIfPresent [plainBinary, sanitizedBinary]
  where
    removeIfPresent path = do
        exists <- doesFileExist path
        when exists (removeFile path)
