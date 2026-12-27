{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-27
module RunProofTests (
    testRunCliPrimitives,
    testRunCliProofSafety,
    testRunIntegerPrimitives,
    testRunPrimitiveConversions,
    testRunProofs,
) where

import AST (Expression (..), Identifier (..), Literal (..))
import qualified Control.Exception
import Data.List (isInfixOf, isSuffixOf)
import Data.Text (Text)
import qualified Data.Text as Text
import Evaluation (Value (..), evaluate, executeIO, unwrapGlued)
import Evaluation.Value (skippedFieldMessage)
import qualified Module
import Parser (parseExpression)
import Support (assert, orFail)
import System.Directory (doesFileExist, findExecutable, getTemporaryDirectory, removeFile)
import System.Environment (getExecutablePath, lookupEnv)
import System.Exit (ExitCode (..))
import System.IO (hClose, openTempFile)
import System.Process (proc, readCreateProcessWithExitCode)
import System.Timeout (timeout)
import TypeChecker (Context, synthesize)
import TypeChecker.RunEnvironment (runtimeEnvironment)
import ProbeSupport (checkText)
import WellFoundedTests (wellFoundedPreamble)

-- | programs that hold a proof which never ends, one for each place a proof can reach a run: an
-- argument of the recursor, a field of a constructor, a let, a where and a scrutinee, and a match
-- on identity and on a proposition with one constructor.
runProbes :: Text
runProbes =
    Text.unlines
        [ "data Box :: Type where"
        , "    MkBox :: Acc Nat NatLt Zero -> Nat -> Box"
        , ""
        , "unbox :: Box -> Nat"
        , "unbox (MkBox _ n) = n"
        , ""
        , "boxLoop :: Nat"
        , "boxLoop = unbox (MkBox (looping (natAcc Zero)) four)"
        , ""
        , "letLoop :: Nat"
        , "letLoop = let p = looping (natAcc six) in accRec {Nat} {NatLt} {\\x -> Nat} halfStep six p"
        , ""
        , "whereLoop :: Nat"
        , "whereLoop = accRec {Nat} {NatLt} {\\x -> Nat} halfStep six proof"
        , "  where"
        , "    proof :: Acc Nat NatLt six"
        , "    proof = looping (natAcc six)"
        , ""
        , "partial loopEq :: (a b :: Nat) -> Id Nat a b -> Id Nat a b"
        , "loopEq a b p = loopEq a b p"
        , ""
        , "reflMatch :: (a b :: Nat) -> Id Nat a b -> Nat"
        , "reflMatch a b p = case loopEq a b p of { Refl -> four }"
        , ""
        , "reflLoop :: Nat"
        , "reflLoop = reflMatch Zero Zero (Refl Nat Zero)"
        , ""
        , "data Both (p q :: Prop) :: Prop where"
        , "    MkBoth :: p -> q -> Both p q"
        , ""
        , "partial loopBoth :: Both (Id Nat Zero Zero) (Id Nat Zero Zero) -> Both (Id Nat Zero Zero) (Id Nat Zero Zero)"
        , "loopBoth p = loopBoth p"
        , ""
        , "bothLoop :: Nat"
        , "bothLoop = case loopBoth (MkBoth (Refl Nat Zero) (Refl Nat Zero)) of { MkBoth a b -> four }"
        , ""
        , "data Holds :: Nat -> Prop where"
        , "    MkHolds :: (n :: Nat) -> Holds n"
        , ""
        , "holdsIndex :: (x :: Nat) -> Holds x -> Nat"
        , "holdsIndex x (MkHolds y) = y"
        , ""
        , "indexRead :: Nat"
        , "indexRead = holdsIndex four (MkHolds four)"
        , ""
        , "indexPrint :: IO Unit"
        , "indexPrint = putStrLn (show (holdsIndex four (MkHolds four)))"
        , ""
        ]

-- | expressions of the probes that a run must compute, with the number each one gives.
numberProbes :: [(String, Text, Int)]
numberProbes =
    [ ("a looping proof of accessibility in the argument of the recursor", "halfLoopSix", 3)
    , ("a looping proof that is a match on a looping function", "halfCaseSix", 3)
    , ("a looping proof in a field of a constructor", "boxLoop", 4)
    , ("a looping proof in a let", "letLoop", 3)
    , ("a looping proof in a where", "whereLoop", 3)
    , ("a looping proof of an identity matched by reflexivity", "reflLoop", 4)
    , ("a looping proof matched by the constructor of a proposition", "bothLoop", 4)
    , ("well founded recursion with a real proof", "halfSix", 3)
    ]

-- | checks integer primitives in the environment used by runs.
testRunIntegerPrimitives :: Context -> IO ()
testRunIntegerPrimitives base = mapM_ (assertInteger base) integerProbes

-- | the division rules a run must observe.
integerProbes :: [(String, Text, Integer)]
integerProbes =
    [ ("division by zero during a run", "primIntDiv 1 0", 0)
    , ("modulo by zero during a run", "primIntMod 7 0", 7)
    ]

-- | checks conversions in the strict environment used by runs.
testRunPrimitiveConversions :: Context -> IO ()
testRunPrimitiveConversions base = mapM_ (assertInteger base) conversionProbes

-- | non-finite floats and invalid character codes must have total run values.
conversionProbes :: [(String, Text, Integer)]
conversionProbes =
    [ ("NaN converts to zero during a run", "primFloatToInt (primFloatDiv 0.0 0.0)", 0)
    , ("positive infinity converts to zero during a run", "primFloatToInt (primFloatDiv 1.0 0.0)", 0)
    , ("negative infinity converts to zero during a run", "primFloatToInt (primFloatDiv (primFloatNeg 1.0) 0.0)", 0)
    , ("NaN truncates to zero during a run", "primFloatTruncate (primFloatDiv 0.0 0.0)", 0)
    , ("infinity truncates to zero during a run", "primFloatTruncate (primFloatDiv 1.0 0.0)", 0)
    , ("negative infinity truncates to zero during a run", "primFloatTruncate (primFloatDiv (primFloatNeg 1.0) 0.0)", 0)
    , ("an invalid code converts to null during a run", "primCharToInt (primIntToChar 1114112)", 0)
    , ("a negative code converts to null during a run", "primCharToInt (primIntToChar (primIntNeg 1))", 0)
    , ("a surrogate code converts to null during a run", "primCharToInt (primIntToChar 55296)", 0)
    ]

-- | runs total primitive results through the public run command.
testRunCliPrimitives :: IO ()
testRunCliPrimitives = do
    runBinary <- findRunBinary
    timeoutBinary <- findExecutable "timeout"
    case timeoutBinary of
        Nothing -> assert False "the timeout command is required for run primitive tests"
        Just timeoutPath -> do
            failures <- concat <$> mapM (runCliOutputProbe runBinary timeoutPath) runCliOutputProbes
            assert (null failures) (unlines failures)

-- | source programs and expected output for total primitive results.
runCliOutputProbes :: [(String, [Text], String)]
runCliOutputProbes =
    [ ("division by zero", ["main :: IO Unit", "main = putStrLn (primIntToString (primIntDiv 1 0))"], "0\n")
    , ("modulo by zero", ["main :: IO Unit", "main = putStrLn (primIntToString (primIntMod 7 0))"], "7\n")
    , ("NaN to integer", ["main :: IO Unit", "main = putStrLn (primIntToString (primFloatToInt (primFloatDiv 0.0 0.0)))"], "0\n")
    , ("positive infinity to integer", ["main :: IO Unit", "main = putStrLn (primIntToString (primFloatToInt (primFloatDiv 1.0 0.0)))"], "0\n")
    , ("negative infinity to integer", ["main :: IO Unit", "main = putStrLn (primIntToString (primFloatToInt (primFloatDiv (primFloatNeg 1.0) 0.0)))"], "0\n")
    , ("NaN truncation", ["main :: IO Unit", "main = putStrLn (primIntToString (primFloatTruncate (primFloatDiv 0.0 0.0)))"], "0\n")
    , ("positive infinity truncation", ["main :: IO Unit", "main = putStrLn (primIntToString (primFloatTruncate (primFloatDiv 1.0 0.0)))"], "0\n")
    , ("negative infinity truncation", ["main :: IO Unit", "main = putStrLn (primIntToString (primFloatTruncate (primFloatDiv (primFloatNeg 1.0) 0.0)))"], "0\n")
    , ("invalid character code", ["main :: IO Unit", "main = putStrLn (primIntToString (primCharToInt (primIntToChar 1114112)))"], "0\n")
    ]

-- | writes one source file, runs it, and checks its exit, output, and diagnostics.
runCliOutputProbe :: FilePath -> FilePath -> (String, [Text], String) -> IO [String]
runCliOutputProbe runBinary timeoutBinary (label, source, expectedOutput) = do
    tempDirectory <- getTemporaryDirectory
    (sourcePath, handle) <- openTempFile tempDirectory "ambiguos-run-value.amb"
    hClose handle
    let sourceText = Text.unlines ["-- author: Walter Linhares", "-- created: 2026-12-27", "-- modified: 2026-12-27", "import prelude", ""] <> Text.unlines source
        command = proc timeoutBinary ["5", runBinary, "+RTS", "-M1g", "-RTS", "run", sourcePath]
    result <- Control.Exception.finally (writeFile sourcePath (Text.unpack sourceText) >> readCreateProcessWithExitCode command "") (removeFile sourcePath)
    let (exitCode, output, errorText) = result
    pure
        ( [label ++ ": run exited " ++ show exitCode | exitCode /= ExitSuccess]
            ++ [label ++ ": stdout was " ++ show output | output /= expectedOutput]
            ++ [label ++ ": stderr was " ++ errorText | not (null errorText)]
        )

-- | finds the built executable used for CLI checks.
findRunBinary :: IO FilePath
findRunBinary = do
    supplied <- lookupEnv "AMBIGUOS_BIN"
    case supplied of
        Just path -> ensureRunBinary path
        Nothing -> do
            testPath <- getExecutablePath
            let testSuffix = "/t/ambiguos-test/build/ambiguos-test/ambiguos-test"
                runSuffix = "/x/ambiguos/build/ambiguos/ambiguos"
            assert (testSuffix `isSuffixOf` testPath) ("cannot locate the CLI beside test executable " ++ testPath)
            let runPath = take (length testPath - length testSuffix) testPath ++ runSuffix
            ensureRunBinary runPath

-- | confirms that the chosen executable exists.
ensureRunBinary :: FilePath -> IO FilePath
ensureRunBinary path = do
    exists <- doesFileExist path
    assert exists ("the CLI executable does not exist: " ++ path)
    pure path

-- | checks positive and negative proofs in both command-line checking modes.
testRunCliProofSafety :: IO ()
testRunCliProofSafety = do
    runBinary <- findRunBinary
    timeoutBinary <- findExecutable "timeout"
    case timeoutBinary of
        Nothing -> assert False "the timeout command is required for proof checks"
        Just timeoutPath -> do
            let modes = [("check", ["check"]), ("check --core", ["check", "--core"])]
            failures <- concat <$> mapM (runMode runBinary timeoutPath) modes
            assert (null failures) (unlines failures)
  where
    runMode runBinary timeoutPath (modeName, modeArguments) =
        concat <$> mapM (runCliProofProbe runBinary timeoutPath modeName modeArguments) cliProofProbes

-- | proof statements that must be accepted or rejected by both checking modes.
cliProofProbes :: [(String, [Text], Bool)]
cliProofProbes =
    [ ("zero division proof", ["goodDiv :: Id Int (primIntDiv 1 0) 0", "goodDiv = Refl Int 0"], True)
    , ("false zero division proof", ["badDiv :: Id Int (primIntDiv 1 0) 1", "badDiv = Refl Int 1"], False)
    , ("zero modulo proof", ["goodMod :: Id Int (primIntMod 7 0) 7", "goodMod = Refl Int 7"], True)
    , ("false zero modulo proof", ["badMod :: Id Int (primIntMod 7 0) 0", "badMod = Refl Int 0"], False)
    , ("NaN conversion proof", ["goodNan :: Id Int (primFloatToInt (primFloatDiv 0.0 0.0)) 0", "goodNan = Refl Int 0"], True)
    , ("false NaN conversion proof", ["badNan :: Id Int (primFloatToInt (primFloatDiv 0.0 0.0)) 1", "badNan = Refl Int 1"], False)
    , ("infinite truncation proof", ["goodTruncate :: Id Int (primFloatTruncate (primFloatDiv 1.0 0.0)) 0", "goodTruncate = Refl Int 0"], True)
    , ("false infinite truncation proof", ["badTruncate :: Id Int (primFloatTruncate (primFloatDiv 1.0 0.0)) 1", "badTruncate = Refl Int 1"], False)
    , ("invalid character proof", ["goodChar :: Id Char (primIntToChar 1114112) '\\0'", "goodChar = Refl Char '\\0'"], True)
    , ("false invalid character proof", ["badChar :: Id Char (primIntToChar 1114112) 'a'", "badChar = Refl Char 'a'"], False)
    , ("zero division byRun proof", ["goodDivRun :: Id Bool (primIntEq (primIntDiv 1 0) 0) True", "goodDivRun = byRun (primIntEq (primIntDiv 1 0) 0)"], True)
    , ("false zero division byRun proof", ["badDivRun :: Id Bool (primIntEq (primIntDiv 1 0) 1) True", "badDivRun = byRun (primIntEq (primIntDiv 1 0) 1)"], False)
    , ("zero modulo byRun proof", ["goodModRun :: Id Bool (primIntEq (primIntMod 7 0) 7) True", "goodModRun = byRun (primIntEq (primIntMod 7 0) 7)"], True)
    , ("false zero modulo byRun proof", ["badModRun :: Id Bool (primIntEq (primIntMod 7 0) 0) True", "badModRun = byRun (primIntEq (primIntMod 7 0) 0)"], False)
    , ("NaN conversion byRun proof", ["goodNanRun :: Id Bool (primIntEq (primFloatToInt (primFloatDiv 0.0 0.0)) 0) True", "goodNanRun = byRun (primIntEq (primFloatToInt (primFloatDiv 0.0 0.0)) 0)"], True)
    , ("false NaN conversion byRun proof", ["badNanRun :: Id Bool (primIntEq (primFloatToInt (primFloatDiv 0.0 0.0)) 1) True", "badNanRun = byRun (primIntEq (primFloatToInt (primFloatDiv 0.0 0.0)) 1)"], False)
    , ("positive infinity conversion byRun proof", ["goodPositiveInfinityRun :: Id Bool (primIntEq (primFloatToInt (primFloatDiv 1.0 0.0)) 0) True", "goodPositiveInfinityRun = byRun (primIntEq (primFloatToInt (primFloatDiv 1.0 0.0)) 0)"], True)
    , ("negative infinity conversion byRun proof", ["goodNegativeInfinityRun :: Id Bool (primIntEq (primFloatToInt (primFloatDiv (primFloatNeg 1.0) 0.0)) 0) True", "goodNegativeInfinityRun = byRun (primIntEq (primFloatToInt (primFloatDiv (primFloatNeg 1.0) 0.0)) 0)"], True)
    , ("infinite truncation byRun proof", ["goodTruncateRun :: Id Bool (primIntEq (primFloatTruncate (primFloatDiv 1.0 0.0)) 0) True", "goodTruncateRun = byRun (primIntEq (primFloatTruncate (primFloatDiv 1.0 0.0)) 0)"], True)
    , ("false infinite truncation byRun proof", ["badTruncateRun :: Id Bool (primIntEq (primFloatTruncate (primFloatDiv 1.0 0.0)) 1) True", "badTruncateRun = byRun (primIntEq (primFloatTruncate (primFloatDiv 1.0 0.0)) 1)"], False)
    , ("invalid character byRun proof", ["goodCharRun :: Id Bool (primCharEq (primIntToChar 1114112) '\\0') True", "goodCharRun = byRun (primCharEq (primIntToChar 1114112) '\\0')"], True)
    , ("false invalid character byRun proof", ["badCharRun :: Id Bool (primCharEq (primIntToChar 1114112) 'a') True", "badCharRun = byRun (primCharEq (primIntToChar 1114112) 'a')"], False)
    ]

-- | checks one proof through a command-line mode under a time limit.
runCliProofProbe :: FilePath -> FilePath -> String -> [String] -> (String, [Text], Bool) -> IO [String]
runCliProofProbe runBinary timeoutBinary modeName modeArguments (label, source, accepted) =
    withTempSource (cliSource source) (runCliProofProbeAt runBinary timeoutBinary modeName modeArguments label accepted)

-- | inspects one proof command result and requires the expected acceptance status.
runCliProofProbeAt :: FilePath -> FilePath -> String -> [String] -> String -> Bool -> FilePath -> IO [String]
runCliProofProbeAt runBinary timeoutBinary modeName modeArguments label accepted sourcePath = do
    let command = proc timeoutBinary (["5", runBinary, "+RTS", "-M1g", "-RTS"] ++ modeArguments ++ [sourcePath])
    (exitCode, output, errorText) <- readCreateProcessWithExitCode command ""
    let correct = if accepted then exitCode == ExitSuccess else exitCode == ExitFailure 1
        reason = "mode " ++ modeName ++ " returned " ++ show exitCode ++ ": " ++ output ++ errorText
    pure [label ++ ": " ++ reason | not correct]

-- | runs a source file with the standard prelude and dated test header.
cliSource :: [Text] -> Text
cliSource source =
    Text.unlines ["-- author: Walter Linhares", "-- created: 2026-12-27", "-- modified: 2026-12-27", "import prelude", ""]
        <> Text.unlines source

-- | writes a temporary source file and removes it after the command finishes.
withTempSource :: Text -> (FilePath -> IO a) -> IO a
withTempSource source action = do
    tempDirectory <- getTemporaryDirectory
    (sourcePath, handle) <- openTempFile tempDirectory "ambiguos-cli-probe.amb"
    hClose handle
    Control.Exception.finally (writeFile sourcePath (Text.unpack source) >> action sourcePath) (removeFile sourcePath)

-- | run every probe against a context that already has the prelude.
testRunProofs :: Context -> IO ()
testRunProofs preludeContext = do
    base <- checkText "run proof probes" preludeContext (wellFoundedPreamble <> runProbes)
    testRunCliProofSafety
    mapM_ (assertNumber base) numberProbes
    testRunIntegerPrimitives base
    testRunPrimitiveConversions base
    testRunCliPrimitives
    assertFieldNotRead base
    assertFieldReported base
    assertOtherPropsRead base
    assertQualifiedAlias

-- | assert that a run finishes with a number within the time allowed.
assertNumber :: Context -> (String, Text, Int) -> IO ()
assertNumber base (label, source, expected) = do
    outcome <- runWithinLimit base source describeNumber
    assert (outcome == Just (show expected)) (label ++ ": a run gave " ++ show outcome)

-- | assert that an integer primitive gives its expected value during a run.
assertInteger :: Context -> (String, Text, Integer) -> IO ()
assertInteger base (label, source, expected) = do
    outcome <- runWithinLimit base source describeInteger
    assert (outcome == Just (show expected)) (label ++ ": a run gave " ++ show outcome)

-- | assert that a field fixed by an index is never read: the run stops with a stuck term and not with a number.
assertFieldNotRead :: Context -> IO ()
assertFieldNotRead base = do
    outcome <- runWithinLimit base "indexRead" describeNumber
    assert (outcome == Just "stuck") ("a run read the index of a proof: " ++ show outcome)

-- | assert that printing a field fixed by an index stops with the error for that field.
assertFieldReported :: Context -> IO ()
assertFieldReported base = do
    elaborated <- elaborate base "indexPrint"
    outcome <- timeout 5000000 (Control.Exception.try (executeIO (evaluate (runtimeEnvironment base) elaborated)))
    case outcome of
        Just (Left failure) ->
            assert (skippedFieldMessage `isInfixOf` show (failure :: Control.Exception.IOException)) ("the error for a skipped field was worded as: " ++ show failure)
        other -> assert False ("printing a skipped field did not fail: " ++ show (fmap (either show (const "ok")) other))

-- | assert that a proposition with several constructors is still matched by its value.
assertOtherPropsRead :: Context -> IO ()
assertOtherPropsRead base = do
    outcome <- runWithinLimit base "splitLess (Succ Zero) (Succ (Succ Zero)) (Refl Bool True)" headName
    assert (outcome == Just "OrRight") ("a run did not match a proposition with several constructors by its value: " ++ show outcome)
  where
    headName value = case unwrapGlued value of
        VCon (Identifier name) _ -> Text.unpack name
        _ -> "stuck"

{- | assert that a match through a qualified alias of a proof constructor also skips the proof.
the fixture imports the module that declares the proposition under an alias and matches a looping
proof with the aliased constructor.
-}
assertQualifiedAlias :: IO ()
assertQualifiedAlias = do
    loaded <- Module.loadModule "test/fixtures/RunProofQualified.amb"
    context <- orFail "qualified run fixture" loaded
    outcome <- runWithinLimit context "qualifiedLoop" describeNumber
    assert (outcome == Just "1") ("a match through a qualified alias gave " ++ show outcome)

-- | reads a value as the number of its successors, or as stuck when it is not a number all the way down.
describeNumber :: Value -> String
describeNumber value = maybe "stuck" show (numberOf value)

-- | reads an integer literal, or reports that the value is not an integer.
describeInteger :: Value -> String
describeInteger value = case unwrapGlued value of
    VLit (LitInt number) -> show number
    _ -> "stuck"

-- | counts the successor constructors of a number, giving nothing for anything else.
numberOf :: Value -> Maybe Int
numberOf value = case unwrapGlued value of
    VCon (Identifier "Zero") [] -> Just 0
    VCon (Identifier "Succ") [(_, predecessor)] -> (+ 1) <$> numberOf predecessor
    _ -> Nothing

-- | elaborates an expression of the probes.
elaborate :: Context -> Text -> IO Expression
elaborate context source = do
    expression <- orFail (Text.unpack source ++ " parse") (parseExpression source)
    (elaborated, _, _) <- orFail (Text.unpack source ++ " elaboration") (synthesize context expression)
    pure elaborated

{- | evaluates an expression of the probes in the environment of a run and describes the result.
the description is forced inside the time limit, so a run that never ends gives nothing instead of
stopping the suite.
-}
runWithinLimit :: Context -> Text -> (Value -> String) -> IO (Maybe String)
runWithinLimit base source describe = do
    elaborated <- elaborate base source
    let description = describe (evaluate (runtimeEnvironment base) elaborated)
    timeout 5000000 (Control.Exception.evaluate (length description `seq` description))
