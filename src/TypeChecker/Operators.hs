{-# LANGUAGE OverloadedStrings #-}

{-
author: Walter Linhares
created: 2026-11-29
modified: 2026-12-18
-}

module TypeChecker.Operators (
    numericBinary,
    numericNegation,
) where

import AST (Expression (..), Identifier (..), PrimOp (..), PrimType (..), Visibility (..))
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Substitution (freeVariables, freshLocalIdentifier)
import TypeChecker.Meta (unfoldApp, zonk)
import TypeChecker.Primitives (coerceNumeric, numericKind, numericPrimitive)
import TypeChecker.Types (Context (..), Elab, TypeError (..), throwError, weakHeadNormalType)
import TypeChecker.Unify (resolveOrDeferInstance, unify)

{- | elaborates prefix negation from the operand type.
primitive numeric types use primitive operations, while other types may use an instance.
-}
numericNegation :: (Context -> Expression -> Elab (Expression, Expression)) -> Context -> Expression -> Elab (Expression, Expression)
numericNegation synthesizeTerm context operand = do
    (elabOperand, operandType0) <- synthesizeTerm context operand
    operandType <- weakHeadNormalType context <$> zonk operandType0
    let
        {- \| selects a primitive negation and checks the operand type. -}
        primitiveNegation primitive target = do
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

{- | elaborates a binary operator using primitive types or class instances.
aliases are normalized before selection and the result keeps the resolved type.
-}
numericBinary :: (Context -> Expression -> Elab (Expression, Expression)) -> Context -> Identifier -> Expression -> Expression -> Elab (Expression, Expression)
numericBinary synthesizeTerm context op left right = do
    (elabLeft, leftType0) <- synthesizeTerm context left
    (elabRight, rightType0) <- synthesizeTerm context right
    leftType <- weakHeadNormalType context <$> zonk leftType0
    rightType <- weakHeadNormalType context <$> zonk rightType0
    case op of
        Identifier "++" -> do
            let
                {- \| identifies a list type after unfolding its application head. -}
                listOperand operandType = case fst (unfoldApp operandType) of
                    Variable (Identifier "List") -> True
                    _ -> False
            case () of
                _ | listOperand leftType || listOperand rightType -> do
                    unify context leftType rightType
                    resultType <- zonk leftType
                    (appendFunction, appendType) <- synthesizeTerm context (Variable (Identifier "append"))
                    unify context appendType (appendFunctionType context resultType)
                    appendFunction' <- zonk appendFunction
                    pure (Application Explicit (Application Explicit appendFunction' elabLeft) elabRight, resultType)
                _ -> arithmetic elabLeft elabRight leftType rightType
        Identifier "==" -> equality False elabLeft elabRight leftType rightType
        Identifier "/=" -> equality True elabLeft elabRight leftType rightType
        _ -> arithmetic elabLeft elabRight leftType rightType
  where
    boolType = Variable (Identifier "Bool")
    charListType = Application Explicit (Variable (Identifier "List")) (PrimType PTChar)

    {- \| selects primitive equality or resolves the matching class dictionary. -}
    equality negated elabLeft elabRight leftType rightType = do
        case () of
            _
                | leftType == boolType || rightType == boolType -> do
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
                    unify context leftType rightType
                    commonType <- zonk leftType
                    dictExpr <-
                        resolveOrDeferInstance
                            context
                            (Application Explicit (Variable (Identifier "Eq")) commonType)
                    let eqAtType = Application Implicit (Variable (Identifier "==")) commonType
                        eqWithDict = Application Instance eqAtType dictExpr
                        core = Application Explicit (Application Explicit eqWithDict elabLeft) elabRight
                        result =
                            if negated
                                then Application Explicit (Variable (Identifier "not")) core
                                else core
                    pure (result, boolType)

    {- \| applies a primitive equality operation and optional negation. -}
    eqPrim negated prim elabLeft elabRight = do
        let core = Application Explicit (Application Explicit (PrimOp prim) elabLeft) elabRight
            result = if negated then Application Explicit (Variable (Identifier "not")) core else core
        pure (result, boolType)

    {- \| selects numeric primitives or a class-based arithmetic method. -}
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
        {- \| coerces operands and applies the selected numeric primitive. -}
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

        {- \| checks whether an unresolved type occurs at the application head. -}
        hasMetaHead ty = case fst (unfoldApp ty) of
            MetaVar _ -> True
            _ -> False

    {- \| converts an integer operand to float or unifies its primitive type. -}
    prepareOperand targetKind operandType operand
        | targetKind == PTFloat && numericKind operandType == Just PTInt =
            pure (coerceNumeric targetKind operand operandType)
        | otherwise = do
            unify context operandType (PrimType targetKind)
            pure operand

    {- \| chooses a shared primitive kind when either operand determines one. -}
    knownPrimitive leftType rightType = case (numericKind leftType, numericKind rightType) of
        (Just PTFloat, _) -> Just PTFloat
        (_, Just PTFloat) -> Just PTFloat
        (Just PTInt, _) -> Just PTInt
        (_, Just PTInt) -> Just PTInt
        (Just PTChar, Just PTChar) -> Just PTChar
        _ -> Nothing

    {- \| recognizes a list of characters after unfolding the type application. -}
    isCharList ty = case unfoldApp ty of
        (Variable (Identifier "List"), [(_, element)]) -> element == PrimType PTChar
        _ -> False

{- | builds an append function type with fresh identities for both arguments.
the ids avoid all locals and free variables already present in the context.
-}
appendFunctionType :: Context -> Expression -> Expression
appendFunctionType context resultType =
    let used = Set.union (Set.fromList (contextLocals context)) (freeVariables resultType)
        first = freshLocalIdentifier (Identifier "_") used
        second = freshLocalIdentifier (Identifier "_") (Set.insert first used)
     in Pi Explicit first resultType (Pi Explicit second resultType resultType)
