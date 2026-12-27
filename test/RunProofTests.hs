{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-27
module RunProofTests (testRunProofs) where

import AST (Expression (..), Identifier (..), Literal (..), PrimOp (..), Visibility (..))
import qualified Control.Exception
import Data.List (isInfixOf, isSuffixOf)
import Data.Text (Text)
import qualified Data.Text as Text
import Evaluation (Value (..), evaluate, executeIO, unwrapGlued)
import Evaluation.Value (Closure (..), Neutral (..), RunBlocker (..), RunBlockerSearch (..), blockedOnSkippedField, emptyEnvironment, environmentFromList, searchRunBlockers, skippedFieldMessage, skippedFieldName)
import qualified Module
import Parser (parseExpression)
import ProbeSupport (checkText)
import Support (assert, orFail)
import System.Directory (doesFileExist, findExecutable, getTemporaryDirectory, removeFile)
import System.Environment (getExecutablePath, lookupEnv)
import System.Exit (ExitCode (..))
import System.IO (hClose, openTempFile)
import System.Process (proc, readCreateProcessWithExitCode)
import System.Timeout (timeout)
import TypeChecker (Context, synthesize)
import TypeChecker.RunEnvironment (runtimeEnvironment)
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
        , "divPrint :: IO Unit"
        , "divPrint = primIOPutStrLn (primIntToString (primIntDiv 1 0))"
        , ""
        , "castPrint :: IO Unit"
        , "castPrint = primIOPutStrLn (primIntToString (primFloatToInt (primFloatDiv 0.0 0.0)))"
        , ""
        , "powPrint :: IO Unit"
        , "powPrint = primIOPutStrLn (primIntToString (primIntPow 2 (primIntNeg 1)))"
        , ""
        ]

-- | CLI programs with stuck actions or output arguments; the final field is expected stdout.
runCliProbes :: [(String, [Text], String, String)]
runCliProbes =
    [
        ( "a stuck condition in main"
        ,
            [ "main :: IO Unit"
            , "main = if primIntEq (primIntDiv 1 0) 1 then putStrLn \"a\" else putStrLn \"b\""
            ]
        , "primIntDiv"
        , ""
        )
    ,
        ( "a stuck literal-pattern scrutinee"
        ,
            [ "act :: Int -> IO Unit"
            , "act 0 = putStrLn \"zero\""
            , "act _ = putStrLn \"other\""
            , "main :: IO Unit"
            , "main = act (primFloatToInt (primFloatDiv 0.0 0.0))"
            ]
        , "primFloatToInt"
        , ""
        )
    ,
        ( "a stuck action after an earlier output"
        ,
            [ "main :: IO Unit"
            , "main = do { putStrLn \"first\"; if primIntEq (primIntPow 2 (primIntNeg 1)) 1 then putStrLn \"a\" else putStrLn \"b\" }"
            ]
        , "primIntPow"
        , "first\n"
        )
    ,
        ( "a stuck if result passed to output"
        ,
            [ "main :: IO Unit"
            , "main = putStrLn (if primIntEq (primIntDiv 1 0) 1 then \"a\" else \"b\")"
            ]
        , "primIntDiv"
        , ""
        )
    ,
        ( "a stuck function result passed to output"
        ,
            [ "f :: Int -> String"
            , "f 0 = \"zero\""
            , "f _ = \"other\""
            , "main :: IO Unit"
            , "main = putStrLn (f (primIntPow 2 (primIntNeg 1)))"
            ]
        , "primIntPow"
        , ""
        )
    ]

-- | adds the checked source header and prelude import to each CLI fixture.
runCliSource :: [Text] -> Text
runCliSource source =
    Text.unlines
        [ "-- author: Walter Linhares"
        , "-- created: 2026-12-27"
        , "-- modified: 2026-12-27"
        , "import prelude"
        , ""
        ]
        <> Text.unlines source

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

-- | run every probe against a context that already has the prelude.
testRunProofs :: Context -> IO ()
testRunProofs preludeContext = do
    base <- checkText "run proof probes" preludeContext (wellFoundedPreamble <> runProbes)
    mapM_ (assertNumber base) numberProbes
    assertFieldNotRead base
    assertFieldReported base
    assertRunFailure base "divPrint" "primIntDiv"
    assertRunFailure base "castPrint" "primFloatToInt"
    assertRunFailure base "powPrint" "primIntPow"
    testRunStuckFailures
    assertOtherPropsRead base
    assertQualifiedAlias

-- | assert that a run finishes with a number within the time allowed.
assertNumber :: Context -> (String, Text, Int) -> IO ()
assertNumber base (label, source, expected) = do
    outcome <- runWithinLimit base source describeNumber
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

-- | asserts that a stuck operation fails quickly and appears in the runtime error.
assertRunFailure :: Context -> Text -> String -> IO ()
assertRunFailure base source operation = do
    elaborated <- elaborate base source
    outcome <- timeout 5000000 $ do
        result <-
            ( Control.Exception.try (executeIO (evaluate (runtimeEnvironment base) elaborated)) ::
                IO (Either Control.Exception.IOException Value)
            )
        case result of
            Left failure -> do
                let message = show failure
                _ <- Control.Exception.evaluate (length message)
                pure (Left message)
            Right _ -> pure (Right ())
    case outcome of
        Just (Left message) ->
            assert (operation `isInfixOf` message) (Text.unpack source ++ ": runtime error did not name " ++ operation ++ ": " ++ message)
        other ->
            assert
                False
                (Text.unpack source ++ ": run did not fail promptly: " ++ show (fmap (either id (const "ok")) other))

-- | runs each action and output case through the built CLI under an external time limit.
testRunStuckFailures :: IO ()
testRunStuckFailures = do
    cliFailures <- runCliFailures
    actionFailures <- concat <$> mapM runStuckAction stuckActionProbes
    let failures = cliFailures ++ actionFailures
    mapM_ (putStrLn . ("FAIL: " ++)) failures
    assert (null failures) "one or more stuck-action tests failed"
    testBlockerSearch

-- | collects failures from all five action and output cases run through the CLI.
runCliFailures :: IO [String]
runCliFailures = do
    runBinary <- findRunBinary
    timeoutBinary <- findExecutable "timeout"
    case timeoutBinary of
        Just timeoutPath -> concat <$> mapM (runCliProbe runBinary timeoutPath) runCliProbes
        Nothing -> pure ["the timeout command is required for stuck run tests"]

-- | finds the executable built beside this test suite or named by the test harness.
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

-- | confirms that the chosen CLI path is an existing file.
ensureRunBinary :: FilePath -> IO FilePath
ensureRunBinary path = do
    exists <- doesFileExist path
    assert exists ("the CLI executable does not exist: " ++ path)
    pure path

-- | collects failures from one action or output probe run through the CLI.
runCliProbe :: FilePath -> FilePath -> (String, [Text], String, String) -> IO [String]
runCliProbe runBinary timeoutBinary (label, sourceLines, operation, expectedOutput) =
    withTempSource (runCliSource sourceLines) (runCliProbeAt runBinary timeoutBinary label operation expectedOutput)

-- | runs a temporary source file and reports its exit, diagnostic, and output failures.
runCliProbeAt :: FilePath -> FilePath -> String -> String -> String -> FilePath -> IO [String]
runCliProbeAt runBinary timeoutBinary label operation expectedOutput sourcePath = do
    let command = proc timeoutBinary ["5", runBinary, "+RTS", "-M1g", "-RTS", "run", sourcePath]
    (exitCode, output, errorText) <- readCreateProcessWithExitCode command ""
    pure
        ( [label ++ ": run exited " ++ show exitCode ++ ": " ++ errorText | exitCode /= ExitFailure 1]
            ++ [label ++ ": error did not name " ++ operation ++ ": " ++ errorText | not (operation `isInfixOf` errorText)]
            ++ [label ++ ": stdout was " ++ show output | output /= expectedOutput]
        )

-- | direct stuck actions that require a safe head or generic diagnostic.
stuckActionProbes :: [(String, Value, String)]
stuckActionProbes =
    [ ("a missing action names its head", VNeutral (NVar (Identifier "missingMain")), "stuck head: missingMain")
    , ("an unnamed neutral gets a general message", VNeutral (NLevel 0), "stuck IO action")
    , ("an application scans its head", VNeutral (NApp (NPrimOp IntDiv []) Explicit (VLit (LitInt 1))), "primIntDiv")
    , ("a match scans its scrutinee", VNeutral (NCase (NPrimOp IntDiv []) Nothing [] emptyEnvironment), "primIntDiv")
    , ("a path eliminator scans its proof", VNeutral (NJ (VLit (LitInt 0)) (VLit (LitInt 0)) (VLit (LitInt 0)) (VLit (LitInt 0)) (VLit (LitInt 0)) (NPrimOp IntPow [])), "primIntPow")
    , ("a constructor scans its arguments", VCon (Identifier "Box") [(Explicit, VPrimOp IntPow [])], "primIntPow")
    , ("a primitive scans its arguments", VNeutral (NPrimOp IntEq [VPrimOp IntDiv []]), "primIntDiv")
    , ("a stuck wrapper scans its value", VNeutral (NStuck (VPrimOp IntPow [])), "primIntPow")
    , ("a glued stuck action does not force its unfolding", VGlued (NPrimOp IntDiv []) (error "the glued unfolding was forced"), "primIntDiv")
    ]

-- | reports whether one unrecognized action gets a safe head or generic message.
runStuckAction :: (String, Value, String) -> IO [String]
runStuckAction (label, action, expected) = do
    outcome <-
        timeout
            5000000
            (Control.Exception.try (executeIO action) :: IO (Either Control.Exception.SomeException Value))
    case outcome of
        Just (Left failure) -> do
            let message = show failure
            pure
                ( [label ++ ": error omitted its cause: " ++ message | not (expected `isInfixOf` message)]
                    ++ [label ++ ": error showed a raw value: " ++ message | "NVar" `isInfixOf` message || "NLevel" `isInfixOf` message]
                )
        Just (Right _) -> pure [label ++ ": the non-action succeeded"]
        Nothing -> pure [label ++ ": the error did not finish promptly"]

-- | checks that blocker search leaves closures and needless glued values untouched and stops on cycles.
testBlockerSearch :: IO ()
testBlockerSearch = do
    let skippedGlued = VGlued (NVar skippedFieldName) (error "the unused glued value was forced")
        stuckGlued = VGlued (NPrimOp IntDiv []) (error "the stuck operation forced the unfolded value")
        hiddenClosure = VLambda Explicit (Identifier "value") Nothing (Closure (Identifier "value") (Variable (Identifier "value")) (error "the closure environment was entered"))
        hiddenMatch =
            VNeutral
                ( NCase
                    (NPrimOp IntDiv [])
                    Nothing
                    []
                    (environmentFromList [(Identifier "captured", error "the match environment was entered")])
                )
    assert (searchRunBlockers [skippedGlued] == RunBlockerFound SkippedProofField) "a skipped field forced the unfolded side of a glued value"
    stuckResult <-
        timeout
            2000000
            (Control.Exception.try (Control.Exception.evaluate (searchRunBlockers [stuckGlued])) :: IO (Either Control.Exception.SomeException RunBlockerSearch))
    case stuckResult of
        Just (Right result) ->
            assert (result == RunBlockerFound (StuckPrimitive IntDiv)) "a stuck operation was not found in a glued value"
        other -> assert False ("blocker search forced or looped in the unfolded value: " ++ show (fmap (either show show) other))
    assert (searchRunBlockers [hiddenClosure] == RunBlockerAbsent) "blocker search entered a closure"
    assert (searchRunBlockers [hiddenMatch] == RunBlockerFound (StuckPrimitive IntDiv)) "blocker search entered a match environment"
    cycleResult <- timeout 2000000 (Control.Exception.evaluate (blockedOnSkippedField stuckCycle))
    assert (cycleResult == Just True) "blocker search did not stop conservatively on a cyclic value"

-- | a cyclic constructor value used to exercise the blocker search limit.
stuckCycle :: Value
stuckCycle = VCon (Identifier "Cycle") [(Explicit, stuckCycle)]

-- | writes a temporary source file and removes it whether the test passes or fails.
withTempSource :: Text -> (FilePath -> IO a) -> IO a
withTempSource source action = do
    tempDirectory <- getTemporaryDirectory
    (sourcePath, handle) <- openTempFile tempDirectory "ambiguos-run-stuck.amb"
    hClose handle
    Control.Exception.finally (writeFile sourcePath (Text.unpack source) >> action sourcePath) (removeFile sourcePath)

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
