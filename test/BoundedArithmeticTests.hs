{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-25

{- | operations whose result or whose work would not fit in memory.

one step of a check can ask for a power with a hundred thousand million digits, or for as many rounds of a
fold. both checkers leave such an operation as it is, so an equation about its value is refused, and a run
stops with an error. operations of an ordinary size are computed as before.
-}
module BoundedArithmeticTests (testBoundedArithmetic) where

import AST (Expression (..), Literal (..), PrimOp (..), Visibility (..))
import Control.Exception (evaluate)
import Core.Check.Primitive (PrimitiveValue (..), primitiveOperation)
import Data.Either (isLeft, isRight)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Text (Text)
import Evaluation (emptyEnvironment, normalize)
import Evaluation.Strict (evalStrictClosed)
import LiteralSemantics (powerWithinBounds, productWithinBounds)
import ProbeSupport (assertProbesWithin)
import Support (assert)
import System.Timeout (timeout)
import TypeChecker (Context)

-- | run the checks of the rules, of the evaluators and of programs.
testBoundedArithmetic :: Context -> IO ()
testBoundedArithmetic preludeContext = do
    testRules
    mapM_ testTooLarge tooLarge
    mapM_ testComputed computed
    assertProbesWithin 20000000 preludeContext acceptedProbes refusedProbes

-- | the shared rules for a product and a power.
testRules :: IO ()
testRules = do
    assert (powerWithinBounds 2 10 == Just 1024 && powerWithinBounds (-3) 3 == Just (-27) && powerWithinBounds 7 0 == Just 1) "a small power is not computed"
    assert ([powerWithinBounds base huge | base <- [0, 1, -1]] == [Just 0, Just 1, Just 1] && powerWithinBounds (-1) (huge + 1) == Just (-1)) "a power of zero or one depends on the size of the exponent"
    quick <- timeout 5000000 (evaluate ([powerWithinBounds base (large + 1) | base <- [0, 1, -1]] == [Just 0, Just 1, Just (-1)]))
    assert (quick == Just True) "a power of zero or one takes a step for each digit of the exponent"
    assert ([powerWithinBounds base 0 | base <- [0, 1, -1, 5]] == replicate 4 (Just 1)) "the power with exponent zero is not one"
    assert (powerWithinBounds 2 (-1) == Nothing && powerWithinBounds 1 (-1) == Nothing) "a negative power has a value"
    assert (powerWithinBounds 2 huge == Nothing && powerWithinBounds (-2) huge == Nothing) "a huge power is computed"
    assert (productWithinBounds (-6) 7 == Just (-42) && productWithinBounds 0 large == Just 0) "a small product is not computed"
    assert (productWithinBounds large large == Nothing) "a huge product is computed"

-- | an exponent for which no computer has the memory.
huge :: Integer
huge = 100000000000

-- | a number of the largest size that is still computed.
large :: Integer
large = 2 ^ (8000000 :: Int)

-- | an operation applied to integer literals.
applied :: PrimOp -> [Integer] -> Expression
applied operation = foldl (Application Explicit) (PrimOp operation) . map (Literal . LitInt)

-- | operations on integers whose result is too large.
tooLarge :: [(String, PrimOp, [Integer])]
tooLarge = [("a power", IntPow, [3, huge]), ("a power of a negative number", IntPow, [-3, huge]), ("a product", IntMul, [large, large])]

-- | such an operation has no value in either checker and is an error in a run.
testTooLarge :: (String, PrimOp, [Integer]) -> IO ()
testTooLarge (label, operation, arguments) = do
    assert (normalize emptyEnvironment (applied operation arguments) == applied operation arguments) (label ++ ": the kernel computes it")
    assert (primitiveOperation operation (map IntegerValue arguments) == Nothing) (label ++ ": the core computes it")
    assert (isLeft (evalStrictClosed 1000 Map.empty Set.empty (applied operation arguments))) (label ++ ": a run computes it")

-- | operations of an ordinary size with their results.
computed :: [(PrimOp, [Integer], Integer)]
computed = [(IntPow, [2, 200], 2 ^ (200 :: Int)), (IntPow, [1, huge], 1), (IntMul, [12, 12], 144)]

-- | every evaluator computes them.
testComputed :: (PrimOp, [Integer], Integer) -> IO ()
testComputed (operation, arguments, result) = do
    assert (normalize emptyEnvironment (applied operation arguments) == Literal (LitInt result)) (show operation ++ ": the kernel does not compute it")
    assert (primitiveOperation operation (map IntegerValue arguments) == Just (IntegerValue result)) (show operation ++ ": the core does not compute it")
    assert (isRight (evalStrictClosed 1000 Map.empty Set.empty (applied operation arguments))) (show operation ++ ": a run does not compute it")

-- | equations about ordinary folds and powers.
acceptedProbes :: [(String, Text)]
acceptedProbes =
    [ ("a power", "small :: Id Int (primIntPow 3 5) 243\nsmall = Refl\n")
    , ("a fold in a run", "small :: Id Bool (primIntEq (primIntFold 10 0 (\\i a -> a + i)) 45) True\nsmall = byRun (primIntEq (primIntFold 10 0 (\\i a -> a + i)) 45)\n")
    ]

-- | equations about ones that are too large, in the type of a program and in a run.
refusedProbes :: [(String, Text, Text)]
refusedProbes =
    [ ("a long fold", "long :: Id Int (primIntFold 1000000000000 0 (\\i a -> a)) 0\nlong = Refl\n", "Type mismatch")
    , ("a long fold in a run", "long :: Id Bool (primIntEq (primIntFold 1000000000000 0 (\\i a -> a)) 0) True\nlong = byRun (primIntEq (primIntFold 1000000000000 0 (\\i a -> a)) 0)\n", "step limit")
    , ("a large power", "large :: Id Int (primIntPow 3 100000000000) 0\nlarge = Refl\n", "Type mismatch")
    , ("a large power in a run", "large :: Id Bool (primIntEq (primIntPow 3 100000000000) 0) True\nlarge = byRun (primIntEq (primIntPow 3 100000000000) 0)\n", "too large")
    ]
