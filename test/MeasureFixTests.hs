{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-26
-- modified: 2026-12-26
module MeasureFixTests (testMeasureFix) where

import AST (Expression (..), Identifier (..))
import Compiler.Driver (CompileOptions (..), CompileSummary (..), EmitTarget (..), compileFile)
import Compiler.LIR (LModule (..))
import Compiler.LIR.Erase (eraseSelectedDefinitions, reachableDefinitions)
import Compiler.LIR.Eval (LValue (..), evalModule)
import Compiler.LIR.Lint (lintModule)
import qualified Control.Exception as Exception
import Core.Gate (axiomUses, verifyCoreContext)
import Data.Either (isRight)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import qualified Data.Text.IO as TextIO
import Evaluation (evaluate, quote)
import Evaluation.Strict (StrictValue (..), evalStrictClosedErased)
import qualified Module
import Parser (parseExpression)
import Pretty (prettyExpression)
import ProbeSupport (assertAccepted, assertRejected, checkText, constructorNames, strictNat)
import Support (assert, orFail)
import System.Directory (createDirectoryIfMissing, findExecutable, getTemporaryDirectory, removePathForcibly)
import System.Exit (ExitCode (..))
import System.Process (proc, readCreateProcessWithExitCode)
import System.Timeout (timeout)
import TypeChecker (Context (..), synthesize)
import TypeChecker.ProofErasure (strictErasure)
import TypeChecker.RunEnvironment (runtimeEnvironment)

{- | recursion on a natural number measure from the wellfounded library:
computing by reflexivity, functionals with two recursive calls, dependent
result families, function results, the unfolding equation, trust footprints,
namespace hygiene, and agreement across all evaluators and native code.
-}
testMeasureFix :: IO ()
testMeasureFix = do
    loaded <- Module.loadModule "wellfounded.amb"
    wellfoundedContext <- orFail "wellfounded library load" loaded
    assert (verifyCoreContext wellfoundedContext == Right ()) "the core rejected wellfounded.amb"
    testLibraryTrustFootprint wellfoundedContext
    base <- checkText "measure fix preamble" wellfoundedContext measureFixPreamble
    assert (verifyCoreContext base == Right ()) "the core rejected the measure fix preamble"
    mapM_ (assertAccepted base) acceptedProbes
    mapM_ (assertRejected base) refusedProbes
    testUserTrustFootprint base
    testEvaluatorAgreement base
    testNativeExecutable
    testNameHygiene

{- | check that the library uses only quotient soundness for its unfolding
equation and leaves the recursive combinator free of axioms.
-}
testLibraryTrustFootprint :: Context -> IO ()
testLibraryTrustFootprint wellfoundedContext = do
    let uses = axiomUses wellfoundedContext
    assert (map fst uses == ["Quot.sound"]) ("wellfounded.amb must use only Quot.sound, found: " ++ show uses)
    case lookup "Quot.sound" uses of
        Just users -> do
            assert (Identifier "measureFixEq" `elem` users) "measureFixEq must appear under Quot.sound"
            assert (Identifier "measureFix" `notElem` users) "measureFix must not depend on any axiom"
            assert (Identifier "measureStep" `notElem` users) "measureStep must not depend on any axiom"
        Nothing -> assert False "Quot.sound missing from wellfounded.amb trust footprint"

{- | check that a user function defined by measure recursion has no axiom
dependency while a proof using its equation depends only on quotient soundness.
-}
testUserTrustFootprint :: Context -> IO ()
testUserTrustFootprint base = do
    context <- checkText "user trust footprint" base trustProbeSource
    let uses = axiomUses context
    assert (map fst uses == ["Quot.sound"]) ("user of wellfounded must use only Quot.sound, found: " ++ show uses)
    case lookup "Quot.sound" uses of
        Just users -> do
            assert (Identifier "userHalf" `notElem` users) "user function via measureFix must not depend on Quot.sound"
            assert (Identifier "userHalfEq" `elem` users) "user equation via measureFixEq must depend on Quot.sound"
        Nothing -> assert False "Quot.sound missing from user trust footprint"
  where
    trustProbeSource =
        Text.unlines
            [ "userHalf :: Nat -> Nat"
            , "userHalf = measureFix {Nat} {\\_ -> Nat} (\\n -> n) mHalfStep"
            , ""
            , "userHalfEq :: (n :: Nat) -> Id Nat (userHalf n) (mHalfStep n (\\y _ -> userHalf y))"
            , "userHalfEq n = measureFixEq {Nat} {\\_ -> Nat} (\\k -> k) mHalfStep n"
            ]

-- | shared measure-recursive definitions covering single, double, dependent and higher-order calls.
measureFixPreamble :: Text
measureFixPreamble =
    Text.unlines
        [ "mOneAbove :: (k :: Nat) -> MeasureLt k (Succ k)"
        , "mOneAbove Zero = Refl Bool True"
        , "mOneAbove (Succ k) = mOneAbove k"
        , ""
        , "mTwoAbove :: (k :: Nat) -> MeasureLt k (Succ (Succ k))"
        , "mTwoAbove Zero = Refl Bool True"
        , "mTwoAbove (Succ k) = mTwoAbove k"
        , ""
        , "mHalfStep :: (n :: Nat) -> ((y :: Nat) -> MeasureLt y n -> Nat) -> Nat"
        , "mHalfStep Zero _ = Zero"
        , "mHalfStep (Succ Zero) _ = Zero"
        , "mHalfStep (Succ (Succ k)) rec = Succ (rec k (mTwoAbove k))"
        , ""
        , "mHalf :: Nat -> Nat"
        , "mHalf = measureFix {Nat} {\\_ -> Nat} (\\n -> n) mHalfStep"
        , ""
        , "mFibStep :: (n :: Nat) -> ((y :: Nat) -> MeasureLt y n -> Nat) -> Nat"
        , "mFibStep Zero _ = Zero"
        , "mFibStep (Succ Zero) _ = Succ Zero"
        , "mFibStep (Succ (Succ k)) rec = addition (rec (Succ k) (mOneAbove (Succ k))) (rec k (mTwoAbove k))"
        , ""
        , "mFib :: Nat -> Nat"
        , "mFib = measureFix {Nat} {\\_ -> Nat} (\\n -> n) mFibStep"
        , ""
        , "MDecode :: Nat -> Type"
        , "MDecode Zero = Nat"
        , "MDecode (Succ _) = Bool"
        , ""
        , "mDecodeStep :: (n :: Nat) -> ((y :: Nat) -> MeasureLt y n -> MDecode y) -> MDecode n"
        , "mDecodeStep Zero _ = Zero"
        , "mDecodeStep (Succ Zero) _ = True"
        , "mDecodeStep (Succ (Succ k)) rec = not (rec (Succ k) (mOneAbove (Succ k)))"
        , ""
        , "mDecode :: (n :: Nat) -> MDecode n"
        , "mDecode = measureFix {Nat} {MDecode} (\\n -> n) mDecodeStep"
        , ""
        , "mAddHalfStep :: (n :: Nat) -> ((y :: Nat) -> MeasureLt y n -> Nat -> Nat) -> Nat -> Nat"
        , "mAddHalfStep Zero _ acc = acc"
        , "mAddHalfStep (Succ Zero) _ acc = acc"
        , "mAddHalfStep (Succ (Succ k)) rec acc = rec k (mTwoAbove k) (Succ acc)"
        , ""
        , "mAddHalf :: Nat -> Nat -> Nat"
        , "mAddHalf = measureFix {Nat} {\\_ -> Nat -> Nat} (\\n -> n) mAddHalfStep"
        , ""
        , "mFour :: Nat"
        , "mFour = Succ (Succ (Succ (Succ Zero)))"
        , ""
        , "mSix :: Nat"
        , "mSix = Succ (Succ mFour)"
        , ""
        , "mIsTwo :: Nat -> Bool"
        , "mIsTwo (Succ (Succ Zero)) = True"
        , "mIsTwo _ = False"
        , ""
        , "mIsEight :: Nat -> Bool"
        , "mIsEight (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) = True"
        , "mIsEight _ = False"
        , ""
        , "mIsSeven :: Nat -> Bool"
        , "mIsSeven (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) = True"
        , "mIsSeven _ = False"
        , ""
        , "mHalfSix :: Nat"
        , "mHalfSix = mHalf mSix"
        , ""
        , "mFibSix :: Nat"
        , "mFibSix = mFib mSix"
        , ""
        , "mDecodeZero :: MDecode Zero"
        , "mDecodeZero = mDecode Zero"
        , ""
        , "mDecodeThree :: MDecode (Succ (Succ (Succ Zero)))"
        , "mDecodeThree = mDecode (Succ (Succ (Succ Zero)))"
        , ""
        , "mAddHalfSixFour :: Nat"
        , "mAddHalfSixFour = mAddHalf mSix mFour"
        ]

-- | natural number literal as nested successor expressions.
numeral :: Int -> Text
numeral count
    | count <= 0 = "Zero"
    | otherwise = "(Succ " <> numeral (count - 1) <> ")"

-- | claims that both the elaborator and the core must accept.
acceptedProbes :: [(String, Text)]
acceptedProbes =
    [ ( "half of 80 computes by reflexivity"
      , "mHalfEighty :: Id Nat (mHalf " <> numeral 80 <> ") " <> numeral 40 <> "\nmHalfEighty = Refl Nat " <> numeral 40 <> "\n"
      )
    , ( "functional using recursion twice computes by reflexivity"
      , "mFibSixRefl :: Id Nat (mFib mSix) " <> numeral 8 <> "\nmFibSixRefl = Refl Nat " <> numeral 8 <> "\n"
      )
    , ( "dependent result family computes by reflexivity at base and step"
      , Text.unlines
            [ "mDecodeZeroRefl :: Id Nat (mDecode Zero) Zero"
            , "mDecodeZeroRefl = Refl Nat Zero"
            , ""
            , "mDecodeThreeRefl :: Id Bool (mDecode (Succ (Succ (Succ Zero)))) True"
            , "mDecodeThreeRefl = Refl Bool True"
            ]
      )
    , ( "function result computes by reflexivity"
      , "mAddHalfRefl :: Id Nat (mAddHalf mSix mFour) " <> numeral 7 <> "\nmAddHalfRefl = Refl Nat " <> numeral 7 <> "\n"
      )
    , ( "unfolding equation holds under a binder for a general measure"
      , "generalEq :: (a :: Type) -> (c :: a -> Type) -> (m :: a -> Nat) -> (f :: (x :: a) -> ((y :: a) -> MeasureLt (m y) (m x) -> c y) -> c x) -> (x :: a) -> Id (c x) (measureFix {a} {c} m f x) (f x (\\y _ -> measureFix {a} {c} m f y))\ngeneralEq a c m f x = measureFixEq {a} {c} m f x\n"
      )
    , ( "unfolding equation for double recursion, dependent result and function result"
      , Text.unlines
            [ "mFibEq :: (n :: Nat) -> Id Nat (mFib n) (mFibStep n (\\y _ -> mFib y))"
            , "mFibEq n = measureFixEq {Nat} {\\_ -> Nat} (\\k -> k) mFibStep n"
            , ""
            , "mDecodeEq :: (n :: Nat) -> Id (MDecode n) (mDecode n) (mDecodeStep n (\\y _ -> mDecode y))"
            , "mDecodeEq n = measureFixEq {Nat} {MDecode} (\\k -> k) mDecodeStep n"
            , ""
            , "mAddHalfEq :: (n :: Nat) -> Id (Nat -> Nat) (mAddHalf n) (mAddHalfStep n (\\y _ -> mAddHalf y))"
            , "mAddHalfEq n = measureFixEq {Nat} {\\_ -> Nat -> Nat} (\\k -> k) mAddHalfStep n"
            ]
      )
    , ( "byRun accepts closed measure recursion facts"
      , Text.unlines
            [ "runHalf :: Id Bool (mIsTwo (mHalf mFour)) True"
            , "runHalf = byRun (mIsTwo (mHalf mFour))"
            , ""
            , "runFib :: Id Bool (mIsEight (mFib mSix)) True"
            , "runFib = byRun (mIsEight (mFib mSix))"
            , ""
            , "runDecode :: Id Bool (mDecode (Succ (Succ (Succ Zero)))) True"
            , "runDecode = byRun (mDecode (Succ (Succ (Succ Zero))))"
            , ""
            , "runAddHalf :: Id Bool (mIsSeven (mAddHalf mSix mFour)) True"
            , "runAddHalf = byRun (mIsSeven (mAddHalf mSix mFour))"
            ]
      )
    ]

-- | negative controls verifying each claim fails when altered.
refusedProbes :: [(String, Text, Text)]
refusedProbes =
    [ ( "control: half of 80 is not 41"
      , "badHalfEighty :: Id Nat (mHalf " <> numeral 80 <> ") " <> numeral 41 <> "\nbadHalfEighty = Refl Nat " <> numeral 41 <> "\n"
      , "Type mismatch"
      )
    , ( "control: fibonacci of 6 is not 7"
      , "badFibSix :: Id Nat (mFib mSix) " <> numeral 7 <> "\nbadFibSix = Refl Nat " <> numeral 7 <> "\n"
      , "Type mismatch"
      )
    , ( "control: dependent result at 3 is not False"
      , "badDecodeThree :: Id Bool (mDecode (Succ (Succ (Succ Zero)))) False\nbadDecodeThree = Refl Bool False\n"
      , "Type mismatch"
      )
    , ( "control: function result gives 7 not 6"
      , "badAddHalf :: Id Nat (mAddHalf mSix mFour) " <> numeral 6 <> "\nbadAddHalf = Refl Nat " <> numeral 6 <> "\n"
      , "Type mismatch"
      )
    , ( "control: false byRun claim is rejected"
      , "badByRun :: Id Bool (mIsTwo (mHalf mSix)) True\nbadByRun = byRun (mIsTwo (mHalf mSix))\n"
      , "did not evaluate to True"
      )
    , ( "control: unfolding equation does not prove a swapped identity"
      , "badEq :: (n :: Nat) -> Id Nat (mHalfStep n (\\y _ -> mHalf y)) (mHalf n)\nbadEq n = measureFixEq {Nat} {\\_ -> Nat} (\\k -> k) mHalfStep n\n"
      , "Type mismatch"
      )
    ]

-- | check that runtime evaluation, strict evaluation and LIR evaluation agree.
testEvaluatorAgreement :: Context -> IO ()
testEvaluatorAgreement base = do
    checkRuntime "mHalfSix" "Succ (Succ (Succ Zero))"
    checkRuntime "mFibSix" "Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))"
    checkRuntime "mDecodeZero" "Zero"
    checkRuntime "mDecodeThree" "True"
    checkRuntime "mAddHalfSixFour" "Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))"
    checkStrict "mHalfSix" (strictNat 3)
    checkStrict "mFibSix" (strictNat 8)
    checkStrict "mDecodeZero" (strictNat 0)
    checkStrict "mDecodeThree" (SValCon (Identifier "True") [])
    checkStrict "mAddHalfSixFour" (strictNat 7)
    checkLir
  where
    env = runtimeEnvironment base
    checkRuntime source expected = do
        parsed <- orFail (Text.unpack source ++ " parse") (parseExpression source)
        (elaborated, _, _) <- orFail (Text.unpack source ++ " elab") (synthesize base parsed)
        let rendered = prettyExpression (quote Set.empty (evaluate env elaborated))
        outcome <- timeout 5000000 (Exception.evaluate (Text.length rendered `seq` rendered))
        assert (outcome == Just expected) ("runtime eval of " ++ Text.unpack source ++ " gave " ++ show outcome)
    checkStrict name expected = do
        let outcome = fmap fst (evalStrictClosedErased (strictErasure base) 50000 (contextValues base) (constructorNames base) (Variable (Identifier name)))
        assert (outcome == Right expected) ("strict eval of " ++ Text.unpack name ++ " gave " ++ show outcome)
    checkLir = do
        let selected = reachableDefinitions base (map Identifier ["mHalfSix", "mFibSix", "mDecodeZero", "mDecodeThree", "mAddHalfSixFour"])
        lmodule <- orFail "measureFix LIR erase" (eraseSelectedDefinitions base selected)
        assert (lintModule lmodule == Right ()) ("measureFix LIR failed lint: " ++ show (lintModule lmodule))
        let conVal name args = case Map.lookup (Identifier name) (lmoduleConstructors lmodule) of
                Just tag -> LValCon tag args
                Nothing -> LValErased
            lirNat :: Int -> LValue
            lirNat count
                | count <= 0 = conVal "Zero" []
                | otherwise = conVal "Succ" [lirNat (count - 1)]
        assert (evalModule lmodule (Identifier "mHalfSix") == Right (lirNat 3)) "LIR mHalfSix mismatch"
        assert (evalModule lmodule (Identifier "mFibSix") == Right (lirNat 8)) "LIR mFibSix mismatch"
        assert (evalModule lmodule (Identifier "mDecodeZero") == Right (lirNat 0)) "LIR mDecodeZero mismatch"
        assert (evalModule lmodule (Identifier "mDecodeThree") == Right (conVal "True" [])) "LIR mDecodeThree mismatch"
        assert (evalModule lmodule (Identifier "mAddHalfSixFour") == Right (lirNat 7)) "LIR mAddHalfSixFour mismatch"

-- | compile a program importing wellfounded to a native binary and verify its output.
testNativeExecutable :: IO ()
testNativeExecutable = do
    clang <- findExecutable "clang"
    opt <- findExecutable "opt"
    assert (clang /= Nothing && opt /= Nothing) "clang and opt are required for the native measureFix test"
    preludeSource <- TextIO.readFile "prelude.amb"
    wellfoundedSource <- TextIO.readFile "wellfounded.amb"
    withScratchDir "measure-native" $ \directory -> do
        TextIO.writeFile (directory ++ "/prelude.amb") preludeSource
        TextIO.writeFile (directory ++ "/wellfounded.amb") wellfoundedSource
        let sourcePath = directory ++ "/Main.amb"
            binaryPath = directory ++ "/Main"
            mainSource =
                Text.unlines ["import prelude", "import wellfounded", ""]
                    <> measureFixPreamble
                    <> Text.unlines
                        [ ""
                        , "sayNat :: Nat -> IO Unit"
                        , "sayNat n = primIOPutStrLn (primIntToString (primNatToInt n))"
                        , ""
                        , "main :: IO Unit"
                        , "main = do"
                        , "    sayNat mHalfSix"
                        , "    sayNat mFibSix"
                        , "    sayNat mDecodeZero"
                        , "    putStrLn (show mDecodeThree)"
                        , "    sayNat mAddHalfSixFour"
                        ]
        TextIO.writeFile sourcePath mainSource
        compiled <- compileFile (CompileOptions sourcePath (Just binaryPath) EmitNative)
        assert (isRight compiled && fmap summaryTarget compiled == Right EmitNative) ("native compilation of measureFix failed: " ++ show compiled)
        (exitCode, stdoutText, stderrText) <- readCreateProcessWithExitCode (proc binaryPath []) ""
        assert (exitCode == ExitSuccess) ("native measureFix binary failed: " ++ stderrText)
        assert (stdoutText == "3\n8\n0\nTrue\n7\n") ("native measureFix output mismatch: " ++ show stdoutText)

-- | check that importing wellfounded does not collide with common user names.
testNameHygiene :: IO ()
testNameHygiene = do
    loaded <- Module.loadModule "wellfounded.amb"
    wfContext <- orFail "wellfounded load for hygiene" loaded
    checked <- checkText "user names beside wellfounded" wfContext userNamesSource
    assert (verifyCoreContext checked == Right ()) "core rejected user names beside wellfounded"
  where
    userNamesSource =
        Text.unlines
            [ "greaterThan :: Nat -> Nat -> Bool"
            , "greaterThan _ _ = False"
            , ""
            , "NatLt :: Nat -> Nat -> Prop"
            , "NatLt _ _ = Id Bool True True"
            , ""
            , "belowSelf :: Nat -> Nat"
            , "belowSelf n = n"
            , ""
            , "belowBound :: Nat -> Nat"
            , "belowBound n = n"
            , ""
            , "pointwise :: Nat -> Nat"
            , "pointwise n = n"
            , ""
            , "extend :: Nat -> Nat"
            , "extend n = n"
            , ""
            , "extendProof :: Nat -> Nat"
            , "extendProof n = n"
            , ""
            , "applyAll :: Nat -> Nat"
            , "applyAll n = n"
            ]

-- | create and clean up a temporary directory under the system temp folder.
withScratchDir :: String -> (FilePath -> IO a) -> IO a
withScratchDir suffix action = do
    tempRoot <- getTemporaryDirectory
    let directory = tempRoot ++ "/ambiguos-" ++ suffix
    Exception.bracket
        (removePathForcibly directory >> createDirectoryIfMissing True directory >> pure directory)
        removePathForcibly
        action
