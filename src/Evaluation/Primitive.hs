{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}

-- author: Walter Linhares
-- created: 2026-11-29
-- modified: 2026-12-27
module Evaluation.Primitive
    ( primitiveArity
    , primitiveVisibilities
    , applyPrimOp
    , valueToText
    , maxReferenceArrayLength
    , isIOPrimOp
    ) where

import AST (Identifier (..), Literal (..), PrimOp (..), PrimType (..), Visibility (..))
import Data.Text (Text)
import FloatLiteral (pattern Ieee)
import LiteralSemantics (characterFromCode, powerWithinBounds, productWithinBounds)
import qualified Data.Text as Text
import Evaluation.Value (Value (..), unwrapGlued)

primitiveArity :: PrimOp -> Int
primitiveArity operation = case operation of
    NatToInt -> 1
    IntNeg -> 1
    FloatNeg -> 1
    CharToInt -> 1
    IntToChar -> 1
    StringLength -> 1
    IntToFloat -> 1
    FloatToInt -> 1
    FloatTruncate -> 1
    IntToString -> 1
    FloatToString -> 1
    CharToString -> 1
    StringToList -> 1
    ListToString -> 1
    FloatSqrt -> 1
    FloatSin -> 1
    FloatCos -> 1
    FloatExp -> 1
    FloatLog -> 1
    IntAdd -> 2
    IntSub -> 2
    IntMul -> 2
    IntDiv -> 2
    IntMod -> 2
    IntPow -> 2
    IntEq -> 2
    IntNeq -> 2
    IntLt -> 2
    IntLe -> 2
    IntGt -> 2
    IntGe -> 2
    BoolEq -> 2
    FloatAdd -> 2
    FloatSub -> 2
    FloatMul -> 2
    FloatDiv -> 2
    FloatEq -> 2
    FloatLt -> 2
    FloatLe -> 2
    FloatGt -> 2
    FloatGe -> 2
    StringAppend -> 2
    StringEq -> 2
    CharEq -> 2
    IntFold -> 4
    StringIndex -> 2
    StringSlice -> 2
    ArrayNew -> 3
    ArrayLength -> 2
    ArrayGet -> 3
    ArraySet -> 4
    IOGetLine -> 0
    IOPutStr -> 1
    IOPutStrLn -> 1
    IOReadFile -> 1
    IOPure -> 2
    IOWriteFile -> 2
    IOBind -> 4

{- | how the arguments of an operation are written, in order.
the type arguments come first and are hidden, and a value of the kernel does not keep that.
-}
primitiveVisibilities :: PrimOp -> [Visibility]
primitiveVisibilities operation = replicate typeArguments Implicit ++ repeat Explicit
  where
    typeArguments = case operation of
        IOBind -> 2
        _ | operation `elem` [IOPure, IntFold, ArrayNew, ArrayLength, ArrayGet, ArraySet] -> 1
        _ -> 0

{- | the largest number of rounds of a fold that a check runs.
a longer fold stays as it is, since the kernel counts no steps. a run has its own budget.
-}
maxFoldRounds :: Integer
maxFoldRounds = 1000000

{- | computes a primitive over literal semantic arguments when its rule is defined.
unknown values stay as the original primitive so later evaluation can inspect them.
-}
applyPrimOp :: (Value -> Value -> Value) -> PrimOp -> [Value] -> Value
applyPrimOp applyValue operation args = case (operation, map unwrapGlued args) of
    (NatToInt, [natVal]) ->
        case natToInteger natVal of
            Just n -> VLit (LitInt n)
            Nothing -> VPrimOp NatToInt args
    (_, [VLit (LitInt a), VLit (LitInt b)])
        | Just result <- intBinary operation a b -> result
    (IntNeg, [VLit (LitInt a)]) -> VLit (LitInt (-a))
    (IntFold, [_ty, VLit (LitInt n), _z, _step]) | n <= maxFoldRounds ->
        case args of
            [_, _, z, step] ->
                let go i acc
                        | i >= n = acc
                        | otherwise = go (i + 1) (applyValue (applyValue step (VLit (LitInt i))) acc)
                 in if n <= 0 then z else go 0 z
            _ -> VPrimOp operation args
    (BoolEq, [VCon (Identifier "True") [], VCon (Identifier "True") []]) -> boolValue True
    (BoolEq, [VCon (Identifier "False") [], VCon (Identifier "False") []]) -> boolValue True
    (BoolEq, [VCon (Identifier "True") [], VCon (Identifier "False") []]) -> boolValue False
    (BoolEq, [VCon (Identifier "False") [], VCon (Identifier "True") []]) -> boolValue False
    (_, [VLit (LitFloat (Ieee a)), VLit (LitFloat (Ieee b))])
        | Just result <- floatBinary operation a b -> result
    (_, [VLit (LitFloat (Ieee a))])
        | Just result <- floatUnary operation a -> result
    (StringAppend, [left, right])
        | Just a <- valueToText left, Just b <- valueToText right -> VLit (LitString (a <> b))
    (StringEq, [left, right])
        | Just a <- valueToText left, Just b <- valueToText right -> boolValue (a == b)
    (StringIndex, [str, VLit (LitInt idx)])
        | Just s <- valueToText str ->
            if idx >= 0 && idx < fromIntegral (Text.length s)
                then VCon (Identifier "Just") [(Implicit, VPrimType PTChar), (Explicit, VLit (LitChar (Text.index s (fromInteger idx))))]
                else VCon (Identifier "Nothing") [(Implicit, VPrimType PTChar)]
    (StringSlice, [str, VLit (LitInt start)])
        | Just s <- valueToText str ->
            VLit (LitString (Text.drop (fromInteger (min (fromIntegral (Text.length s)) (max 0 start))) s))
    (ArrayLength, [_ty, array])
        | Just count <- arrayLengthOf array -> VLit (LitInt count)
    (ArrayGet, [_ty, array, VLit (LitInt position)])
        | Just count <- arrayLengthOf array
        , position >= 0 && position < count
        , Just element <- arrayElement array position ->
            element
    (CharEq, [VLit (LitChar a), VLit (LitChar b)]) -> boolValue (a == b)
    (IntToFloat, [VLit (LitInt a)]) -> VLit (LitFloat (Ieee (fromInteger a)))
    (FloatToInt, [VLit (LitFloat (Ieee value))]) ->
        VLit (LitInt (if isNaN value || isInfinite value then 0 else round value))
    (FloatTruncate, [VLit (LitFloat (Ieee value))]) ->
        VLit (LitInt (if isNaN value || isInfinite value then 0 else truncate value))
    (IntToString, [VLit (LitInt n)]) -> VLit (LitString (Text.pack (show n)))
    (FloatToString, [VLit (LitFloat (Ieee n))]) -> VLit (LitString (Text.pack (show n)))
    (CharToString, [VLit (LitChar c)]) -> VLit (LitString (Text.singleton c))
    (StringLength, [str])
        | Just s <- valueToText str -> VLit (LitInt (fromIntegral (Text.length s)))
    (CharToInt, [VLit (LitChar c)]) -> VLit (LitInt (fromIntegral (fromEnum c)))
    (IntToChar, [VLit (LitInt code)]) ->
        VLit (LitChar (maybe '\0' id (characterFromCode code)))
    (StringToList, [str])
        | Just s <- valueToText str -> textToList s
    (ListToString, [str])
        | Just s <- valueToText str -> VLit (LitString s)
    _ -> VPrimOp operation args
  where
    boolValue True = VCon (Identifier "True") []
    boolValue False = VCon (Identifier "False") []
    -- | computes an integer operation and preserves bounded-result failures.
    intBinary op a b = case op of
        IntAdd -> Just (VLit (LitInt (a + b)))
        IntSub -> Just (VLit (LitInt (a - b)))
        IntMul -> VLit . LitInt <$> productWithinBounds a b
        IntDiv -> Just (VLit (LitInt (if b == 0 then 0 else a `div` b)))
        IntMod -> Just (VLit (LitInt (if b == 0 then a else a `mod` b)))
        IntPow -> VLit . LitInt <$> powerWithinBounds a b
        IntEq -> Just (boolValue (a == b))
        IntNeq -> Just (boolValue (a /= b))
        IntLt -> Just (boolValue (a < b))
        IntLe -> Just (boolValue (a <= b))
        IntGt -> Just (boolValue (a > b))
        IntGe -> Just (boolValue (a >= b))
        _ -> Nothing
    floatBinary op a b = case op of
        FloatAdd -> Just (VLit (LitFloat (Ieee (a + b))))
        FloatSub -> Just (VLit (LitFloat (Ieee (a - b))))
        FloatMul -> Just (VLit (LitFloat (Ieee (a * b))))
        FloatDiv -> Just (VLit (LitFloat (Ieee (a / b))))
        FloatEq -> Just (boolValue (a == b))
        FloatLt -> Just (boolValue (a < b))
        FloatLe -> Just (boolValue (a <= b))
        FloatGt -> Just (boolValue (a > b))
        FloatGe -> Just (boolValue (a >= b))
        _ -> Nothing
    floatUnary op a = case op of
        FloatNeg -> Just (VLit (LitFloat (Ieee (-a))))
        FloatSqrt -> Just (VLit (LitFloat (Ieee (sqrt a))))
        FloatSin -> Just (VLit (LitFloat (Ieee (sin a))))
        FloatCos -> Just (VLit (LitFloat (Ieee (cos a))))
        FloatExp -> Just (VLit (LitFloat (Ieee (exp a))))
        FloatLog -> Just (VLit (LitFloat (Ieee (log a))))
        _ -> Nothing
    natToInteger val = case unwrapGlued val of
        VCon (Identifier "Zero") [] -> Just 0
        VCon (Identifier "Succ") natArgs ->
            case [v | (Explicit, v) <- natArgs] of
                [n] -> (+ 1) <$> natToInteger n
                _ -> Nothing
        _ -> Nothing
    textToList = Text.foldr (\c rest -> VCon (Identifier ":") [items, (Explicit, VLit (LitChar c)), (Explicit, rest)]) (VCon (Identifier "[]") [items])
    items = (Implicit, VPrimType PTChar)

-- | Arrays are kept as their constructing primitive applications and only
-- observed through these views, so building one allocates nothing. A new array
-- longer than the reference bound, or an update outside its array, is not an
-- array here: such applications stay neutral instead of being clamped.
maxReferenceArrayLength :: Integer
maxReferenceArrayLength = 1000000

arrayLengthOf :: Value -> Maybe Integer
arrayLengthOf value = case unwrapGlued value of
    VPrimOp ArrayNew [_, count, _]
        | VLit (LitInt n) <- unwrapGlued count, n >= 0, n <= maxReferenceArrayLength -> Just n
    VPrimOp ArraySet [_, array, index, _]
        | VLit (LitInt position) <- unwrapGlued index -> do
            count <- arrayLengthOf array
            if position >= 0 && position < count then Just count else Nothing
    _ -> Nothing

arrayElement :: Value -> Integer -> Maybe Value
arrayElement value position = case unwrapGlued value of
    VPrimOp ArrayNew [_, _, initial] -> Just initial
    VPrimOp ArraySet [_, array, index, replacement]
        | VLit (LitInt target) <- unwrapGlued index ->
            if target == position then Just replacement else arrayElement array position
    _ -> Nothing

isIOPrimOp :: PrimOp -> Bool
isIOPrimOp operation = operation `elem`
    [ IOPure
    , IOBind
    , IOPutStr
    , IOPutStrLn
    , IOGetLine
    , IOReadFile
    , IOWriteFile
    ]

valueToText :: Value -> Maybe Text
valueToText val = case unwrapGlued val of
    VLit (LitString s) -> Just s
    VCon (Identifier "[]") _ -> Just Text.empty
    VCon (Identifier ":") constructorArgs ->
        case [v | (Explicit, v) <- constructorArgs] of
            [charVal, rest] -> case unwrapGlued charVal of
                VLit (LitChar c) -> Text.cons c <$> valueToText rest
                _ -> Nothing
            _ -> Nothing
    _ -> Nothing
