{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-25

{- | a primitive operation that cannot compute is written back as the application it was.

a value of the kernel keeps the arguments of an operation without telling which of them are hidden, and
the core compares and types an application by that. the type argument of an operation on arrays, folds
and actions, and the one of a list cell, have to be hidden again when the value becomes a term.
-}
module PrimitiveQuoteTests (testPrimitiveQuotes) where

import AST (Expression (..), Identifier (..), Literal (..), PrimOp (..), PrimType (..), Visibility (..))
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import qualified Data.Text as Text
import Evaluation (emptyEnvironment, evaluateWeakHeadNormalForm, normalize)
import ProbeSupport (assertProbes, checkText)
import Support (assert)
import TypeChecker (Context)
import TypeChecker.Primitives (primitiveOpType, primitiveValues)

-- | run the checks of every operation, of the cells of a list and of programs.
testPrimitiveQuotes :: Context -> IO ()
testPrimitiveQuotes preludeContext = do
    mapM_ testVisibilities [(name, operation) | (name, PrimOp operation) <- Map.toList primitiveValues]
    testCells
    _ <- checkText "the cells of a text" preludeContext "same :: Id (List Char) (primStringToList \"ab\") ('a' : \"b\")\nsame = Refl\n"
    assertProbes preludeContext acceptedProbes refusedProbes

-- | how each argument of an operation is written, read from its type.
argumentVisibilities :: Expression -> [Visibility]
argumentVisibilities ty = case ty of
    Pi visibility _ _ codomain -> visibility : argumentVisibilities codomain
    _ -> []

-- | an operation applied to variables, whole and with one argument missing, is its own normal form.
testVisibilities :: (Identifier, PrimOp) -> IO ()
testVisibilities (name, operation) = mapM_ unchanged [length visibilities, max 0 (length visibilities - 1)]
  where
    visibilities = argumentVisibilities (primitiveOpType operation)
    unchanged count = do
        let term = foldl (\function (visibility, position) -> Application visibility function (Variable (Identifier ("x" <> Text.pack (show position))))) (PrimOp operation) (zip (take count visibilities) [1 :: Int ..])
        assert (normalize emptyEnvironment term == term) (show name ++ " with " ++ show count ++ " arguments has the normal form " ++ show (normalize emptyEnvironment term))
        assert (evaluateWeakHeadNormalForm emptyEnvironment term == term) (show name ++ " with " ++ show count ++ " arguments has the weak head normal form " ++ show (evaluateWeakHeadNormalForm emptyEnvironment term))

-- | the cells that an operation makes from a text have the type of their items.
testCells :: IO ()
testCells = assert (hiddenArguments (normalize emptyEnvironment (Application Explicit (PrimOp StringToList) (Literal (LitString "a")))) == [PrimType PTChar]) "a cell made from a text has no type of its items"
  where
    hiddenArguments term = case term of
        Application Implicit _ argument -> [argument]
        Application _ function _ -> hiddenArguments function
        _ -> []

-- | equations between operations that wait for a variable or do not compute.
acceptedProbes :: [(String, Text)]
acceptedProbes =
    [ ("an array with an unknown length", "same :: (n :: Int) -> Id Int (primArrayLength (primArrayNew n 0)) (primArrayLength (primArrayNew n (primIntSub 1 1)))\nsame n = Refl\n")
    , ("an element at an unknown place", "same :: (i :: Int) -> Id Int (primArrayGet (primArrayNew 2 5) i) (primArrayGet (primArrayNew (primIntAdd 1 1) 5) i)\nsame i = Refl\n")
    , ("a fold of an unknown length", "same :: (n :: Int) -> Id Int (primIntFold n 0 (\\i a -> a)) (primIntFold n (primIntSub 1 1) (\\i a -> a))\nsame n = Refl\n")
    , ("a fold that is too long", "same :: Id Int (primIntFold 1000000000000 0 (\\i a -> a)) (primIntFold 1000000000000 0 (\\i a -> a))\nsame = Refl\n")
    , ("an action", "same :: (n :: Int) -> Id (IO Int) (primIOPure n) (primIOPure (primIntAdd n 0)) -> Id (IO Int) (primIOPure n) (primIOPure (primIntAdd n 0))\nsame n p = p\n")
    ]

-- | equations between different arrays and folds.
refusedProbes :: [(String, Text, Text)]
refusedProbes =
    [ ("arrays of two lengths", "bad :: (n :: Int) -> Id Int (primArrayLength (primArrayNew n 0)) (primArrayLength (primArrayNew 3 0))\nbad n = Refl\n", "Type mismatch")
    , ("folds with two starts", "bad :: (n :: Int) -> Id Int (primIntFold n 0 (\\i a -> a)) (primIntFold n 1 (\\i a -> a))\nbad n = Refl\n", "Type mismatch")
    ]
