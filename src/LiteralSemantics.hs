-- author: Walter Linhares
-- created: 2026-12-18
-- modified: 2026-12-25
module LiteralSemantics (
    characterFromCode,
    powerWithinBounds,
    productWithinBounds,
    literalPatternMatches,
    literalPatternsEquivalent,
    literalPatternsOverlap,
    sameFloatForConversion,
) where

import AST (Literal (..))
import Data.Char (chr)
import GHC.Float (castDoubleToWord64)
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

{- | compares float terms according to core conversion semantics.
NaNs convert to NaNs, while signed zeros remain distinct.
-}
sameFloatForConversion :: Double -> Double -> Bool
sameFloatForConversion left right = (isNaN left && isNaN right) || castDoubleToWord64 left == castDoubleToWord64 right

{- | checks whether an actual literal selects a literal pattern.
Float patterns use bitwise equality and reject every NaN.
-}
literalPatternMatches :: Literal -> Literal -> Bool
literalPatternMatches (LitFloat actual) (LitFloat pattern) =
    not (isNaN actual || isNaN pattern) && castDoubleToWord64 actual == castDoubleToWord64 pattern
literalPatternMatches actual pattern = actual == pattern

-- | reports whether two literal patterns can select the same runtime value.
literalPatternsOverlap :: Literal -> Literal -> Bool
literalPatternsOverlap = literalPatternMatches

-- | compares pattern literals by their representation, preserving NaN identity.
literalPatternsEquivalent :: Literal -> Literal -> Bool
literalPatternsEquivalent (LitFloat left) (LitFloat right) = sameFloatForConversion left right
literalPatternsEquivalent left right = left == right
