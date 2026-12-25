-- author: Walter Linhares
-- created: 2026-12-18
-- modified: 2026-12-25
module LiteralSemantics (
    characterFromCode,
    literalPatternMatches,
    literalPatternsEquivalent,
    literalPatternsOverlap,
    sameFloatForConversion,
) where

import AST (Literal (..))
import Data.Char (chr)
import GHC.Float (castDoubleToWord64)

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
