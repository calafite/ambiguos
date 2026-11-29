{-# LANGUAGE OverloadedStrings #-}

module TypeChecker.Operators
    ( numericBinary
    ) where

import AST (Expression (..), Identifier (..), PrimOp (..), PrimType (..), Visibility (..))
import TypeChecker.Meta (unfoldApp, zonk)
import TypeChecker.Primitives (coerceNumeric, numericKind, numericPrimitive)
import TypeChecker.Types (Context, Elab, TypeError (..), throwError)
import TypeChecker.Unify (resolveOrDeferInstance, unify)

numericBinary :: (Context -> Expression -> Elab (Expression, Expression)) -> Context -> Identifier -> Expression -> Expression -> Elab (Expression, Expression)
numericBinary synthesizeTerm context op left right = do
    (elabLeft, leftType0) <- synthesizeTerm context left
    (elabRight, rightType0) <- synthesizeTerm context right
    leftType <- zonk leftType0
    rightType <- zonk rightType0
    case op of
        Identifier "++" -> do
            case fst (unfoldApp leftType) of
                Variable (Identifier "List") -> do
                    unify context leftType rightType
                    resultType <- zonk leftType
                    (appendFunction, _) <- synthesizeTerm context (Variable (Identifier "append"))
                    pure (Application Explicit (Application Explicit appendFunction elabLeft) elabRight, resultType)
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
