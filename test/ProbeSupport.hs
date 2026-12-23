{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-23
module ProbeSupport (
    checkText,
    assertAccepted,
    assertRejected,
    constructorNames,
    strictNat,
) where

import AST (Identifier (..))
import Core.Gate (verifyCoreContext)
import qualified Data.Map.Strict as Map
import Data.Set (Set)
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import Evaluation.Strict (StrictValue (..))
import Parser (parseProgram)
import Support (assert, orFail)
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
