-- author: Walter Linhares
-- created: 2026-12-08
-- modified: 2026-12-27
module RuntimeTests (testRuntimeABI) where

import Control.Exception (finally)
import Control.Monad (when)
import Data.List (isInfixOf)
import System.Directory (doesFileExist, findExecutable, removeFile)
import System.Environment (getEnvironment)
import System.Exit (ExitCode (..))
import System.Process (CreateProcess (..), proc, readCreateProcessWithExitCode)
import Support (assert)

-- | temporary paths for the ordinary and sanitizer runtime fixtures.
plainBinary, sanitizedBinary :: FilePath
plainBinary = "/tmp/ambiguos-runtime-abi-test"
sanitizedBinary = "/tmp/ambiguos-runtime-asan"

-- | builds a strict C runtime fixture with any additional compiler options.
compileArguments :: [String] -> FilePath -> [String]
compileArguments extra output =
    ["-std=c99", "-Wall", "-Wextra", "-Werror", "-pedantic", "-DAMB_DEBUG"]
        ++ extra
        ++ ["-Irts", "test/runtime_abi_test.c", "rts/amb_rts.c", "-lm", "-o", output]

{- | compiles the C ABI fixture with Clang and runs it in both memory modes.
the sanitizer build is checked but not run because its memory use exceeds the suite cap.
-}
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
                (characterCode, characterOut, characterErr) <-
                    readCreateProcessWithExitCode (proc plainBinary ["invalid-int-to-char"]) ""
                assert
                    (characterCode == ExitSuccess && null characterOut && null characterErr)
                    ("invalid character codes map to null: " ++ characterOut ++ characterErr)
                mapM_
                    ( \(mode, message) -> do
                        (deathCode, _, deathErr) <- readCreateProcessWithExitCode (proc plainBinary [mode]) ""
                        assert (deathCode /= ExitSuccess && message `isInfixOf` deathErr) ("the array fixture aborts for " ++ mode ++ ": " ++ deathErr)
                    )
                    [ ("array-get-negative", "array index out of bounds")
                    , ("array-get-high", "array index out of bounds")
                    , ("array-set-high", "array index out of bounds")
                    , ("array-negative-length", "array length out of range")
                    , ("array-wrong-kind", "expected an array")
                    , ("nat-wrong-kind", "expected a Nat")
                    , ("bool-wrong-kind", "expected a Bool")
                    , ("char-eq-wrong-kind", "expected a Char")
                    , ("char-to-int-wrong-kind", "expected a Char")
                    , ("int-to-char-wrong-kind", "expected an integer")
                    ]
                (sanitizeCode, sanitizeOut, sanitizeErr) <-
                    readCreateProcessWithExitCode
                        (proc compiler (compileArguments ["-fsanitize=address,undefined", "-fno-omit-frame-pointer"] sanitizedBinary))
                        ""
                assert (sanitizeCode == ExitSuccess) ("runtime ABI fixture compiles with sanitizers: " ++ sanitizeOut ++ sanitizeErr)
            )
                `finally` mapM_ removeIfPresent [plainBinary, sanitizedBinary]
  where
    -- | removes a generated runtime binary when it exists.
    removeIfPresent path = do
        exists <- doesFileExist path
        when exists (removeFile path)
