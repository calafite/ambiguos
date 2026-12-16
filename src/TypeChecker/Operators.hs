{-# LANGUAGE OverloadedStrings #-}

module TypeChecker.Operators
    ( numericBinary
    , numericNegation
    ) where

import AST (Expression (..), Identifier (..), PrimOp (..), PrimType (..), Visibility (..))
import TypeChecker.Meta (unfoldApp, zonk)
import TypeChecker.Primitives (coerceNumeric, numericKind, numericPrimitive)
import qualified Data.Map.Strict as Map
import TypeChecker.Types (Context (..), Elab, TypeError (..), throwError, weakHeadNormalType)
import TypeChecker.Unify (resolveOrDeferInstance, unify)

-- | Prefix negation @-e@. The parser cannot know the operand's type, so it
-- reads every negation as 'IntNeg' unless the operand starts with a float
-- literal; the operand's type decides here, as it does for the binary
-- operators. Int and Float operands use the primitive negations, an operand
-- of unknown type defaults to Int (so @\x -> -x@ is @Int -> Int@), and any
-- other type goes through the 'Neg' class when it is in scope.
numericNegation :: (Context -> Expression -> Elab (Expression, Expression)) -> Context -> Expression -> Elab (Expression, Expression)
numericNegation synthesizeTerm context operand = do
    (elabOperand, operandType0) <- synthesizeTerm context operand
    operandType <- weakHeadNormalType context <$> zonk operandType0
    let primitiveNegation primitive target = do
            unify context operandType (PrimType target)
            pure (Application Explicit (PrimOp primitive) elabOperand, PrimType target)
    case numericKind operandType of
        Just PTFloat -> primitiveNegation FloatNeg PTFloat
        Just PTInt -> primitiveNegation IntNeg PTInt
        _ -> case fst (unfoldApp operandType) of
            MetaVar _ -> primitiveNegation IntNeg PTInt
            _
                | Map.member negClass (contextRecords context) -> do
                    dict <- resolveOrDeferInstance context (Application Explicit (Variable negClass) operandType)
                    let method = Application Instance (Application Implicit (Variable (Identifier "negate")) operandType) dict
                    pure (Application Explicit method elabOperand, operandType)
                | otherwise -> primitiveNegation IntNeg PTInt
  where
    negClass = Identifier "Neg"

numericBinary :: (Context -> Expression -> Elab (Expression, Expression)) -> Context -> Identifier -> Expression -> Expression -> Elab (Expression, Expression)
numericBinary synthesizeTerm context op left right = do
    (elabLeft, leftType0) <- synthesizeTerm context left
    (elabRight, rightType0) <- synthesizeTerm context right
    -- Aliases such as @type String = [Char]@ are unfolded, so that the
    -- operator is chosen by the type they stand for.
    leftType <- weakHeadNormalType context <$> zonk leftType0
    rightType <- weakHeadNormalType context <$> zonk rightType0
    case op of
        Identifier "++" -> do
            let listOperand operandType = case fst (unfoldApp operandType) of
                    Variable (Identifier "List") -> True
                    _ -> False
            case () of
                _ | listOperand leftType || listOperand rightType -> do
                    unify context leftType rightType
                    resultType <- zonk leftType
                    (appendFunction, appendType) <- synthesizeTerm context (Variable (Identifier "append"))
                    unify context appendType (Pi Explicit (Identifier "_") resultType (Pi Explicit (Identifier "_") resultType resultType))
                    appendFunction' <- zonk appendFunction
                    pure (Application Explicit (Application Explicit appendFunction' elabLeft) elabRight, resultType)
                _ -> arithmetic elabLeft elabRight leftType rightType
        Identifier "==" -> equality False elabLeft elabRight leftType rightType
        Identifier "/=" -> equality True elabLeft elabRight leftType rightType
        _ -> arithmetic elabLeft elabRight leftType rightType
  where
    boolType = Variable (Identifier "Bool")
    charListType = Application Explicit (Variable (Identifier "List")) (PrimType PTChar)

    equality negated elabLeft elabRight leftType rightType = do
        case () of
            _ | leftType == boolType || rightType == boolType -> do
                  unify context leftType boolType
                  unify context rightType boolType
                  eqPrim negated BoolEq elabLeft elabRight
              | isCharList leftType || isCharList rightType -> do
                  unify context leftType charListType
                  unify context rightType charListType
                  eqPrim negated StringEq elabLeft elabRight
              | Just PTFloat <- knownPrimitive leftType rightType -> do
                  unify context leftType (PrimType PTFloat)
                  unify context rightType (PrimType PTFloat)
                  eqPrim negated FloatEq elabLeft elabRight
              | Just PTChar <- knownPrimitive leftType rightType -> do
                  unify context leftType (PrimType PTChar)
                  unify context rightType (PrimType PTChar)
                  eqPrim negated CharEq elabLeft elabRight
              | Just PTInt <- knownPrimitive leftType rightType -> do
                  unify context leftType (PrimType PTInt)
                  unify context rightType (PrimType PTInt)
                  eqPrim negated IntEq elabLeft elabRight
              | otherwise -> do
                  -- Non-primitive types: resolve an Eq instance dictionary and
                  -- apply its (==) method to the operands.
                  unify context leftType rightType
                  commonType <- zonk leftType
                  dictExpr <- resolveOrDeferInstance context
                      (Application Explicit (Variable (Identifier "Eq")) commonType)
                  let eqAtType = Application Implicit (Variable (Identifier "==")) commonType
                      eqWithDict = Application Instance eqAtType dictExpr
                      core = Application Explicit (Application Explicit eqWithDict elabLeft) elabRight
                      result = if negated
                              then Application Explicit (Variable (Identifier "not")) core
                              else core
                  pure (result, boolType)

    eqPrim negated prim elabLeft elabRight = do
        let core = Application Explicit (Application Explicit (PrimOp prim) elabLeft) elabRight
            result = if negated then Application Explicit (Variable (Identifier "not")) core else core
        pure (result, boolType)

    arithmetic elabLeft elabRight leftType rightType = do
        case knownPrimitive leftType rightType of
            Just targetKind | targetKind `elem` [PTInt, PTFloat] -> primitiveArithmetic targetKind
            _ | op == Identifier "^" && (hasMetaHead leftType || hasMetaHead rightType) -> primitiveArithmetic PTInt
            _ -> do
                unify context leftType rightType
                commonType <- zonk leftType
                className <- case op of
                    Identifier "+" -> pure "Add"
                    Identifier "-" -> pure "Sub"
                    Identifier "*" -> pure "Mul"
                    Identifier "/" -> pure "Div"
                    Identifier "%" -> pure "Mod"
                    Identifier "++" -> pure "Concat"
                    Identifier ">" -> pure "Ord"
                    Identifier "<" -> pure "Ord"
                    Identifier ">=" -> pure "Ord"
                    Identifier "<=" -> pure "Ord"
                    _ -> throwError (TypeMismatch leftType rightType)
                let classType = Application Explicit (Variable (Identifier className)) commonType
                dict <- resolveOrDeferInstance context classType
                let method = Application Implicit (Variable op) commonType
                    core = Application Explicit (Application Instance method dict) elabLeft
                    result = Application Explicit core elabRight
                    comparison = className == "Ord"
                pure (result, if comparison then boolType else commonType)
      where
        primitiveArithmetic targetKind = do
            let target = PrimType targetKind
                comparison = op `elem` map Identifier ["<", "<=", ">", ">="]
            left' <- prepareOperand targetKind leftType elabLeft
            right' <- prepareOperand targetKind rightType elabRight
            case numericPrimitive op targetKind of
                Nothing -> throwError (TypeMismatch target leftType)
                Just primitive -> do
                    let core = Application Explicit (Application Explicit (PrimOp primitive) left') right'
                    pure (core, if comparison then boolType else target)

        hasMetaHead ty = case fst (unfoldApp ty) of
            MetaVar _ -> True
            _ -> False

    prepareOperand targetKind operandType operand
        | targetKind == PTFloat && numericKind operandType == Just PTInt =
            pure (coerceNumeric targetKind operand operandType)
        | otherwise = do
            unify context operandType (PrimType targetKind)
            pure operand

    knownPrimitive leftType rightType = case (numericKind leftType, numericKind rightType) of
        (Just PTFloat, _) -> Just PTFloat
        (_, Just PTFloat) -> Just PTFloat
        (Just PTInt, _) -> Just PTInt
        (_, Just PTInt) -> Just PTInt
        (Just PTChar, Just PTChar) -> Just PTChar
        _ -> Nothing

    isCharList ty = case unfoldApp ty of
        (Variable (Identifier "List"), [(_, element)]) -> element == PrimType PTChar
        _ -> False
