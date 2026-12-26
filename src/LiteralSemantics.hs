-- author: Walter Linhares
-- created: 2026-12-18
-- modified: 2026-12-25
module LiteralSemantics (
    characterFromCode,
    powerWithinBounds,
    productWithinBounds,
    literalPatternMatches,
    literalPatternsOverlap,
) where

import AST (Literal (..))
import Data.Char (chr)
import FloatLiteral (isNaNFloat)
import GHC.Num.Integer (integerLog2)

{- | the largest number of binary digits that one multiplication or power may ask for.
a check computes these operations in one step, so without a limit one step could need more memory than
there is, and the process would end without an answer.
-}
maximalBits :: Integer
maximalBits = 8388608

-- | the number of binary digits of an integer without its sign.
bitLength :: Integer -> Integer
bitLength number
    | number == 0 = 0
    | otherwise = toInteger (integerLog2 (abs number)) + 1

-- | a product, or nothing when it is too large to be computed in one step.
productWithinBounds :: Integer -> Integer -> Maybe Integer
productWithinBounds left right
    | left == 0 || right == 0 || bitLength left + bitLength right <= maximalBits = Just (left * right)
    | otherwise = Nothing

{- | a power, or nothing when the exponent is negative or the result is too large to be computed in one step.
a power of zero, one or minus one is never large. it is read off the exponent, which can be so long that
even one step for each of its digits would not end.
-}
powerWithinBounds :: Integer -> Integer -> Maybe Integer
powerWithinBounds base power
    | power < 0 = Nothing
    | power == 0 = Just 1
    | abs base <= 1 = Just (if even power then abs base else base)
    | bitLength base * power <= maximalBits = Just (base ^ power)
    | otherwise = Nothing

{- | the character with a code point, or nothing when no character has it.
a character is a unicode scalar value. the surrogate code points are left out: a text cannot hold
them, so a list with one would become another list when it is kept as a text.
-}
characterFromCode :: Integer -> Maybe Char
characterFromCode code
    | code < 0 || code > 0x10FFFF = Nothing
    | code >= 0xD800 && code <= 0xDFFF = Nothing
    | otherwise = Just (chr (fromInteger code))

{- | tells whether a literal is selected by a literal pattern.
it is when the two are the same literal. a pattern that is not a number selects nothing, not even itself; no
source text can write one, and two of them can be merged because they select the same values.
-}
literalPatternMatches :: Literal -> Literal -> Bool
literalPatternMatches actual expected = actual == expected && not (isUndefinedNumber expected)
  where
    isUndefinedNumber literal = case literal of
        LitFloat number -> isNaNFloat number
        _ -> False

-- | tells whether two literal patterns can select the same value.
literalPatternsOverlap :: Literal -> Literal -> Bool
literalPatternsOverlap = literalPatternMatches
