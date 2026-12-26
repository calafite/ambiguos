{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE ViewPatterns #-}

-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-25

{- | the float literal of the syntax, which is a sequence of bits and not a number.

two literals are equal when they have the same bits, so the two zeros are two literals, as every evaluator
and the runtime have it. there is one rule for the values that are not a number: they are all one literal,
because no operation of the language tells them apart. equality and order follow from that alone, so nothing
that is derived from them, such as a set, a map or the removal of duplicates, can merge two literals that a program
can distinguish.

the comparison of numbers, for which the zeros are equal and nothing equals a value that is not a number,
belongs to the primitive operations. they have to ask for the number by name.
-}
module FloatLiteral (
    FloatLiteral,
    pattern Ieee,
    floatBits,
    floatFromBits,
    floatFromNumber,
    isNaNFloat,
    isNegativeFloat,
    negatedFloat,
) where

import Data.Bits (complementBit, testBit)
import Data.Ord (comparing)
import Data.Word (Word64)
import GHC.Float (castDoubleToWord64, castWord64ToDouble)

-- | a float literal, held by its bits.
newtype FloatLiteral = FloatLiteral Word64

instance Eq FloatLiteral where
    left == right = identity left == identity right

instance Ord FloatLiteral where
    compare = comparing identity

instance Show FloatLiteral where
    showsPrec precedence (Ieee number) = showsPrec precedence number

-- | the number of a literal, for the arithmetic of the primitive operations and for nothing else.
pattern Ieee :: Double -> FloatLiteral
pattern Ieee number <- (castWord64ToDouble . floatBits -> number)
    where
        Ieee number = FloatLiteral (castDoubleToWord64 number)

{-# COMPLETE Ieee #-}

-- | what a literal is compared by: its bits, or the same bits for every value that is not a number.
identity :: FloatLiteral -> Word64
identity literal
    | isNaNFloat literal = 0x7FF8000000000000
    | otherwise = floatBits literal

-- | the bits of a literal as they are, also for a value that is not a number.
floatBits :: FloatLiteral -> Word64
floatBits (FloatLiteral bits) = bits

-- | the literal with the given bits.
floatFromBits :: Word64 -> FloatLiteral
floatFromBits = FloatLiteral

-- | the literal of a number that a program writes.
floatFromNumber :: Double -> FloatLiteral
floatFromNumber = Ieee

-- | tell whether a literal is not a number.
isNaNFloat :: FloatLiteral -> Bool
isNaNFloat (Ieee number) = isNaN number

-- | the literal with the other sign. it changes one bit and rounds nothing, so it needs no arithmetic on numbers.
negatedFloat :: FloatLiteral -> FloatLiteral
negatedFloat literal = FloatLiteral (floatBits literal `complementBit` 63)

-- | tell whether a literal is written with a minus, which the negative zero is too.
isNegativeFloat :: FloatLiteral -> Bool
isNegativeFloat literal = testBit (floatBits literal) 63 && not (isNaNFloat literal)
