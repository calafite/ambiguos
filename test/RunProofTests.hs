{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-27
module RunProofTests (testRunProofs) where

import AST (Expression, Identifier (..))
import qualified Control.Exception
import Data.Text (Text)
import qualified Data.Text as Text
import Data.List (isInfixOf)
import Evaluation (Value (..), evaluate, executeIO, unwrapGlued)
import Evaluation.Value (skippedFieldMessage)
import qualified Module
import Parser (parseExpression)
import Support (assert, orFail)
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

-- | run every probe against a context that already has the prelude.
testRunProofs :: Context -> IO ()
testRunProofs preludeContext = do
    base <- checkText "run proof probes" preludeContext (wellFoundedPreamble <> runProbes)
    mapM_ (assertNumber base) numberProbes
    assertFieldNotRead base
    assertFieldReported base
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
