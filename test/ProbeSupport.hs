{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-24
module ProbeSupport (
    checkText,
    assertAccepted,
    assertRejected,
    assertProbes,
    assertProbesWithin,
    probeFailures,
    constructorNames,
    strictNat,
) where

import AST (Identifier (..))
import Control.Exception (evaluate)
import Core.Gate (verifyCoreContext)
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe)
import Data.Set (Set)
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import Evaluation.Strict (StrictValue (..))
import Parser (parseProgram)
import Support (assert, orFail)
import System.Timeout (timeout)
import TypeChecker (Context (..), checkStatements, renderTypeDiagnostic)
import TypeChecker.Types (DataInfo (..))

-- | parse and check source text in a context, stopping the suite on any failure.
checkText :: String -> Context -> Text -> IO Context
checkText label context source = do
    statements <- orFail (label ++ " parse") (parseProgram source)
    (updated, _, _) <- orFail label (checkStatements context statements)
    pure updated

-- | assert that the elaborator accepts a program and the core agrees on the whole context.
assertAccepted :: Context -> (String, Text) -> IO ()
assertAccepted base (label, source) = do
    updated <- checkText label base source
    assert (verifyCoreContext updated == Right ()) (label ++ ": the core rejected an accepted program")

{- | check a table of accepted programs and a table of refused ones, and report every probe with another outcome at once.
an accepted program must also pass the core, and a refused one must be refused with the given text.
-}
assertProbes :: Context -> [(String, Text)] -> [(String, Text, Text)] -> IO ()
assertProbes base accepted refused =
    assert (null failures) (unlines failures)
  where
    failures = probeFailures base accepted refused

-- | every probe of the two tables with another outcome, one text each.
probeFailures :: Context -> [(String, Text)] -> [(String, Text, Text)] -> [String]
probeFailures base accepted refused = concatMap (acceptedFailure base) accepted ++ concatMap (refusedFailure base) refused

{- | the same check for programs that a faulty checker would never finish.
each probe has the given number of microseconds, and one that is still running then is a failure of its own.
-}
assertProbesWithin :: Int -> Context -> [(String, Text)] -> [(String, Text, Text)] -> IO ()
assertProbesWithin limit base accepted refused = do
    failures <- traverse finished ([(label, acceptedFailure base probe) | probe@(label, _) <- accepted] ++ [(label, refusedFailure base probe) | probe@(label, _, _) <- refused])
    assert (all null failures) (unlines (concat failures))
  where
    finished (label, failures) = fromMaybe [label ++ ": the check did not end"] <$> timeout limit (evaluate (length (concat failures) `seq` failures))

-- | what is wrong with a program that both checkers must accept, or nothing.
acceptedFailure :: Context -> (String, Text) -> [String]
acceptedFailure base (label, source) = case probeOutcome base source of
    Left message -> [label ++ ": refused: " ++ Text.unpack message]
    Right updated -> [label ++ ": the core rejected an accepted program: " ++ show failure | Left failure <- [verifyCoreContext updated]]

-- | what is wrong with a program that the elaborator must refuse with the given text, or nothing.
refusedFailure :: Context -> (String, Text, Text) -> [String]
refusedFailure base (label, source, expected) = case probeOutcome base source of
    Left message -> [label ++ ": diagnostic does not mention " ++ Text.unpack expected ++ ": " ++ Text.unpack message | not (expected `Text.isInfixOf` message)]
    Right _ -> [label ++ ": the elaborator accepted the program"]

-- | the context a program leads to, or the text of the refusal.
probeOutcome :: Context -> Text -> Either Text Context
probeOutcome base source = do
    statements <- either (Left . Text.pack . show) Right (parseProgram source)
    (updated, _, _) <- either (Left . renderTypeDiagnostic Nothing Nothing) Right (checkStatements base statements)
    pure updated

-- | assert that the elaborator rejects a program with the expected diagnostic text.
assertRejected :: Context -> (String, Text, Text) -> IO ()
assertRejected base (label, source, expected) = do
    statements <- orFail (label ++ " parse") (parseProgram source)
    case checkStatements base statements of
        Left diagnostic ->
            assert
                (expected `Text.isInfixOf` renderTypeDiagnostic Nothing Nothing diagnostic)
                (label ++ ": diagnostic does not mention " ++ Text.unpack expected ++ ": " ++ show diagnostic)
        Right _ -> assert False (label ++ ": the elaborator accepted the program")

-- | the names of every constructor of the context, which the strict evaluator needs to tell data from functions.
constructorNames :: Context -> Set Identifier
constructorNames context = Set.fromList [constructor | info <- Map.elems (contextData context), (constructor, _) <- dataConstructors info]

-- | a natural number as the strict value of its constructors.
strictNat :: Int -> StrictValue
strictNat count
    | count <= 0 = SValCon (Identifier "Zero") []
    | otherwise = SValCon (Identifier "Succ") [strictNat (count - 1)]
