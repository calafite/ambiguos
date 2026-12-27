{-# LANGUAGE PatternSynonyms #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-27

{- | the primitive operations the core computes.

the elaborator evaluates an operation on known arguments while it checks a program, so a type that
mentions one, such as an identity between the sum of two numbers and its value, is accepted there. the
independent core must reach the same value or it would reject what the elaborator accepted. this module
holds the pure rules for integers, natural numbers, truth values, characters and texts. integer division
by zero returns zero and integer modulo by zero returns the dividend. non-finite float-to-integer
conversions return zero, and invalid integer-to-character conversions return the null character. a
negative power stays unevaluated. the core computes literal float division with IEEE semantics and no other
float arithmetic except changing the sign. arrays are left out: the core gives them types and computes
nothing with them. each rule below reduces only arguments whose primitive forms were read as literals by
the core itself.
-}
module Core.Check.Primitive (
    ArgumentForm (..),
    PrimitiveValue (..),
    argumentForms,
    isComputed,
    primitiveOperation,
) where

import AST (PrimOp (..))
import Data.Maybe (isJust)
import Data.Text (Text)
import qualified Data.Text as Text
import FloatLiteral (FloatLiteral, negatedFloat, pattern Ieee)
import LiteralSemantics (characterFromCode, powerWithinBounds, productWithinBounds)

-- | a known argument of an operation, or what an operation computes.
data PrimitiveValue
    = IntegerValue !Integer
    | FloatValue !FloatLiteral
    | BooleanValue !Bool
    | CharacterValue !Char
    | TextValue !Text
    | OptionalCharacterValue !(Maybe Char)
    deriving (Eq, Show)

-- | how an argument is read. a natural number is counted and becomes an integer.
data ArgumentForm
    = IntegerForm
    | NaturalForm
    | FloatForm
    | BooleanForm
    | CharacterForm
    | TextForm
    deriving (Eq, Show)

-- | how the arguments of an operation are read, or nothing for one that is not computed from its values alone.
argumentForms :: PrimOp -> Maybe [ArgumentForm]
argumentForms operation = case operation of
    IntNeg -> Just [IntegerForm]
    FloatNeg -> Just [FloatForm]
    FloatDiv -> Just [FloatForm, FloatForm]
    FloatToInt -> Just [FloatForm]
    FloatTruncate -> Just [FloatForm]
    IntToChar -> Just [IntegerForm]
    IntToString -> Just [IntegerForm]
    NatToInt -> Just [NaturalForm]
    BoolEq -> Just [BooleanForm, BooleanForm]
    CharEq -> Just [CharacterForm, CharacterForm]
    CharToInt -> Just [CharacterForm]
    CharToString -> Just [CharacterForm]
    StringAppend -> Just [TextForm, TextForm]
    StringEq -> Just [TextForm, TextForm]
    StringLength -> Just [TextForm]
    StringIndex -> Just [TextForm, IntegerForm]
    StringSlice -> Just [TextForm, IntegerForm]
    StringToList -> Just [TextForm]
    ListToString -> Just [TextForm]
    _
        | operation `elem` [IntAdd, IntSub, IntMul, IntDiv, IntMod, IntPow, IntEq, IntNeq, IntLt, IntLe, IntGt, IntGe] -> Just [IntegerForm, IntegerForm]
        | otherwise -> Nothing

-- | tell whether the core has a rule for an operation. a fold has one of its own, since it takes a function.
isComputed :: PrimOp -> Bool
isComputed operation = operation == IntFold || isJust (argumentForms operation)

{- | the value of an operation on known arguments.

division and remainder use the same integer quotient rule as the elaborator; division by zero returns
zero and modulo by zero returns the dividend. negative powers and oversized results have no value.
non-finite float-to-integer conversions return zero, and invalid character codes return the null
character. a place outside a text has no character, and a text slice starts at the nearest end.
-}
primitiveOperation :: PrimOp -> [PrimitiveValue] -> Maybe PrimitiveValue
primitiveOperation operation arguments = case (operation, arguments) of
    (IntNeg, [IntegerValue value]) -> Just (IntegerValue (negate value))
    (FloatNeg, [FloatValue value]) -> Just (FloatValue (negatedFloat value))
    (FloatDiv, [FloatValue (Ieee left), FloatValue (Ieee right)]) -> Just (FloatValue (Ieee (left / right)))
    (FloatToInt, [FloatValue (Ieee value)]) ->
        Just (IntegerValue (if isNaN value || isInfinite value then 0 else round value))
    (FloatTruncate, [FloatValue (Ieee value)]) ->
        Just (IntegerValue (if isNaN value || isInfinite value then 0 else truncate value))
    (IntToChar, [IntegerValue code]) -> Just (CharacterValue (maybe '\0' id (characterFromCode code)))
    (IntToString, [IntegerValue value]) -> Just (TextValue (Text.pack (show value)))
    (NatToInt, [IntegerValue count]) -> Just (IntegerValue count)
    (BoolEq, [BooleanValue left, BooleanValue right]) -> Just (BooleanValue (left == right))
    (CharEq, [CharacterValue left, CharacterValue right]) -> Just (BooleanValue (left == right))
    (CharToInt, [CharacterValue character]) -> Just (IntegerValue (toInteger (fromEnum character)))
    (CharToString, [CharacterValue character]) -> Just (TextValue (Text.singleton character))
    (StringAppend, [TextValue left, TextValue right]) -> Just (TextValue (left <> right))
    (StringEq, [TextValue left, TextValue right]) -> Just (BooleanValue (left == right))
    (StringLength, [TextValue text]) -> Just (IntegerValue (toInteger (Text.length text)))
    (StringIndex, [TextValue text, IntegerValue place]) -> Just (OptionalCharacterValue (characterAt text place))
    (StringSlice, [TextValue text, IntegerValue start]) -> Just (TextValue (Text.drop (fromInteger (min (toInteger (Text.length text)) (max 0 start))) text))
    (StringToList, [TextValue text]) -> Just (TextValue text)
    (ListToString, [TextValue text]) -> Just (TextValue text)
    (_, [IntegerValue left, IntegerValue right]) -> integerOperation operation left right
    _ -> Nothing
  where
    characterAt text place
        | place >= 0 && place < toInteger (Text.length text) = Just (Text.index text (fromInteger place))
        | otherwise = Nothing

-- | the value of an operation on two integers.
integerOperation :: PrimOp -> Integer -> Integer -> Maybe PrimitiveValue
integerOperation operation left right = case operation of
    IntAdd -> Just (IntegerValue (left + right))
    IntSub -> Just (IntegerValue (left - right))
    IntMul -> IntegerValue <$> productWithinBounds left right
    IntDiv -> Just (IntegerValue (if right == 0 then 0 else left `div` right))
    IntMod -> Just (IntegerValue (if right == 0 then left else left `mod` right))
    IntPow -> IntegerValue <$> powerWithinBounds left right
    IntEq -> Just (BooleanValue (left == right))
    IntNeq -> Just (BooleanValue (left /= right))
    IntLt -> Just (BooleanValue (left < right))
    IntLe -> Just (BooleanValue (left <= right))
    IntGt -> Just (BooleanValue (left > right))
    IntGe -> Just (BooleanValue (left >= right))
    _ -> Nothing
