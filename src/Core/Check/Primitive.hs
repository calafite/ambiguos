-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-25

{- | the integer operations the core computes.

the elaborator evaluates an operation on integer literals while it checks a
program, so a type that mentions one, such as an identity between the sum of two
numbers and its value, is accepted there. the independent core must reach the
same value or it would reject what the elaborator accepted. this module holds the
pure rules for the integer family: arithmetic, negation and comparisons. an
operation with no value, such as a division by zero or a negative power, has
none here either and stays unevaluated.
-}
module Core.Check.Primitive (
    PrimitiveValue (..),
    integerArity,
    integerOperation,
) where

import AST (PrimOp (..))
import LiteralSemantics (powerWithinBounds, productWithinBounds)

-- | what an integer operation computes: a number or a truth value.
data PrimitiveValue
    = IntegerValue Integer
    | BooleanValue Bool
    deriving (Eq, Show)

{- | how many arguments an integer operation takes, or nothing for any other
operation, which the core does not compute.
-}
integerArity :: PrimOp -> Maybe Int
integerArity operation = case operation of
    IntNeg -> Just 1
    IntAdd -> Just 2
    IntSub -> Just 2
    IntMul -> Just 2
    IntDiv -> Just 2
    IntMod -> Just 2
    IntPow -> Just 2
    IntEq -> Just 2
    IntNeq -> Just 2
    IntLt -> Just 2
    IntLe -> Just 2
    IntGt -> Just 2
    IntGe -> Just 2
    _ -> Nothing

{- | the value of an integer operation on integer arguments.

division and remainder round toward minus infinity, as the elaborator's do. an
operation applied to the wrong number of arguments, a division by zero, a
negative power and a result that is too large have no value.
-}
integerOperation :: PrimOp -> [Integer] -> Maybe PrimitiveValue
integerOperation operation arguments = case (operation, arguments) of
    (IntNeg, [value]) -> Just (IntegerValue (negate value))
    (IntAdd, [left, right]) -> Just (IntegerValue (left + right))
    (IntSub, [left, right]) -> Just (IntegerValue (left - right))
    (IntMul, [left, right]) -> IntegerValue <$> productWithinBounds left right
    (IntDiv, [left, right]) | right /= 0 -> Just (IntegerValue (left `div` right))
    (IntMod, [left, right]) | right /= 0 -> Just (IntegerValue (left `mod` right))
    (IntPow, [left, right]) -> IntegerValue <$> powerWithinBounds left right
    (IntEq, [left, right]) -> Just (BooleanValue (left == right))
    (IntNeq, [left, right]) -> Just (BooleanValue (left /= right))
    (IntLt, [left, right]) -> Just (BooleanValue (left < right))
    (IntLe, [left, right]) -> Just (BooleanValue (left <= right))
    (IntGt, [left, right]) -> Just (BooleanValue (left > right))
    (IntGe, [left, right]) -> Just (BooleanValue (left >= right))
    _ -> Nothing
