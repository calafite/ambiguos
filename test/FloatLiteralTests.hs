-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-25

{- | the equality of float literals, on which every comparison, set and map of the checker rests.

it is the equality of bits, except that all values that are not a number are one literal.
-}
module FloatLiteralTests (testFloatLiterals) where

import AST (Literal (..), Pattern (..))
import Control.Monad (forM_)
import Data.List (nub)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import FloatLiteral (FloatLiteral, floatBits, floatFromBits, floatFromNumber, isNaNFloat, isNegativeFloat, negatedFloat)
import LiteralSemantics (literalPatternMatches, literalPatternsOverlap)
import Support (assert)

-- | numbers at the edges, with values that are not a number and differ in their bits.
testFloatLiterals :: IO ()
testFloatLiterals = do
    assert (floatBits zero /= floatBits negativeZero && zero /= negativeZero) "the zeros are one literal"
    assert (compare zero negativeZero /= EQ && compare zero negativeZero == invert (compare negativeZero zero)) "the zeros have no order"
    assert (all isNaNFloat undefinedNumbers && length (nub (map floatBits undefinedNumbers)) == 4) "the values that are not a number have the same bits"
    forM_ [(left, right) | left <- everything, right <- everything] $ \(left, right) -> do
        let label = show (floatBits left, floatBits right)
            same = floatBits left == floatBits right || (isNaNFloat left && isNaNFloat right)
        assert ((left == right) == same) ("equality " ++ label)
        assert ((compare left right == EQ) == same) ("order " ++ label)
        assert ((LitFloat left == LitFloat right) == same) ("the equality of the literals " ++ label)
        assert (length (nub [PatLit (LitFloat left), PatLit (LitFloat right)]) == (if same then 1 else 2)) ("the removal of duplicate patterns " ++ label)
        assert (Set.size (Set.fromList [left, right]) == (if same then 1 else 2)) ("a set " ++ label)
        assert (Map.size (Map.fromList [(left, ()), (right, ())]) == (if same then 1 else 2)) ("a map " ++ label)
        assert (literalPatternMatches (LitFloat left) (LitFloat right) == (same && not (isNaNFloat right))) ("a pattern selects " ++ label)
        assert (literalPatternsOverlap (LitFloat left) (LitFloat right) == (same && not (isNaNFloat right))) ("patterns overlap " ++ label)
    forM_ everything $ \literal -> do
        assert (floatBits (negatedFloat (negatedFloat literal)) == floatBits literal) ("the sign changed twice " ++ show literal)
        assert (floatBits (negatedFloat literal) /= floatBits literal) ("the sign changed once " ++ show literal)
    assert (negatedFloat zero == negativeZero) "the other sign of zero is not the negative zero"
    assert (map isNegativeFloat [zero, negativeZero, floatFromNumber 1.5, floatFromNumber (-1.5), floatFromNumber (-1 / 0)] == [False, True, False, True, True]) "a sign is read wrongly"
    assert (not (any isNegativeFloat undefinedNumbers)) "a value that is not a number has a sign"
  where
    zero = floatFromNumber 0
    negativeZero = floatFromNumber (-0.0)
    everything = undefinedNumbers ++ numbers
    invert ordering = case ordering of
        LT -> GT
        EQ -> EQ
        GT -> LT

-- | values that are not a number, with four different sequences of bits.
undefinedNumbers :: [FloatLiteral]
undefinedNumbers = map floatFromBits [0x7FF8000000000000, 0xFFF8000000000000, 0x7FF8000000000001, 0x7FF0000000000001]

-- | zeros, the smallest and largest numbers, neighbours that a printed form could merge, and the infinities.
numbers :: [FloatLiteral]
numbers = map floatFromBits [0, 0x8000000000000000, 1, 0x8000000000000001, 0x000FFFFFFFFFFFFF, 0x0010000000000000, 0x7FEFFFFFFFFFFFFF, 0x7FF0000000000000, 0xFFF0000000000000] ++ map floatFromNumber [0.1, 0.1 + 0.2, 0.3, 1, 1.5, -1.5]
