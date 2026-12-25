{-# LANGUAGE OverloadedStrings #-}

{-
author: Walter Linhares
created: 2026-11-29
modified: 2026-12-25
-}

module TypeChecker.Operators (
    declaredOperator,
    asPrimitiveOperator,
    numericBinary,
    numericNegation,
    requirePrimitiveNegation,
) where

import AST (Expression (..), Identifier (..), PrimOp (..), PrimType (..), Visibility (..))
import Control.Monad (unless)
import Data.Either (isRight)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Evaluation (Neutral (..), Value (..), evaluate)
import Evaluation.Value (unwrapGlued)
import Substitution (freeVariables, freshLocalIdentifier, freshLocalIdentifiers)
import TypeChecker.BuiltinData (requireBuiltinData)
import TypeChecker.Meta (unfoldApp, zonk)
import TypeChecker.Primitives (coerceNumeric, numericKind, numericOperator, numericPrimitive, primitiveOpType)
import TypeChecker.Types (Context (..), Elab, TypeError (..), lookupVisible, throwError, weakHeadNormalType)
import TypeChecker.Unify (resolveOrDeferInstance, solvePendingInstances, unify)

-- | how a term is elaborated and its type found, given by the caller to avoid a cycle of modules.
type Synthesis = Context -> Expression -> Elab (Expression, Expression)

{- | tells whether an operator has a meaning that the program declares, which is then the only one it has.
the operators of the standard prelude are read by the rules of this module, since its declarations for
the primitive types are the primitive operations.
-}
declaredOperator :: Context -> Identifier -> Bool
declaredOperator context name =
    numericOperator name && Set.notMember name (contextTrustedNames context) && isRight (lookupVisible name context)

{- | writes the use of a declared operator with the primitive operation when the declaration is that operation.
the two are equal by computation. the primitive one is what the checkers know rules for, such as the one
for an integer that gets smaller. an instance that the operands decide is found first.
-}
asPrimitiveOperator :: Context -> Expression -> Elab Expression
asPrimitiveOperator context use = do
    solvePendingInstances
    solved <- zonk use
    pure $ case solved of
        Application Explicit (Application Explicit function left) right
            | Just operation <- primitiveMeaning context 2 function ->
                Application Explicit (Application Explicit (PrimOp operation) left) right
        _ -> solved

{- | the primitive operation that a function of the given number of arguments computes, if it is one.
the function is applied to variables that occur nowhere else, and the operation must get them in order.
-}
primitiveMeaning :: Context -> Int -> Expression -> Maybe PrimOp
primitiveMeaning context count function =
    case unwrapGlued (evaluate (contextEnv context) (foldl (Application Explicit) function (map Variable operands))) of
        VPrimOp operation arguments | [name | VNeutral (NVar name) <- map unwrapGlued arguments] == operands -> Just operation
        _ -> Nothing
  where
    operands = freshLocalIdentifiers (replicate count (Identifier "_operand")) (Set.union (Set.fromList (contextLocals context)) (freeVariables function))

{- | requires the negation that an instance gives for a primitive number to be the primitive one.
a prefix minus before such a number is always the primitive operation, so another method for it would be
a second meaning of one sign.
-}
requirePrimitiveNegation :: Context -> Identifier -> Expression -> [(Identifier, Expression)] -> Elab ()
requirePrimitiveNegation context className carrier methods =
    case numericKind (weakHeadNormalType context carrier) of
        Just PTInt -> requireOperation PTInt IntNeg
        Just PTFloat -> requireOperation PTFloat FloatNeg
        _ -> pure ()
  where
    negations = [method | className == Identifier "Neg", (Identifier "negate", method) <- methods]
    requireOperation kind operation =
        unless (all ((== Just operation) . primitiveMeaning context 1) negations) (throwError (NegationNotPrimitive kind))

{- | elaborates prefix negation from the operand type.
primitive numeric types use primitive operations, while other types may use an instance.
-}
numericNegation :: Synthesis -> Context -> Expression -> Elab (Expression, Expression)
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
                    method <- methodAt synthesizeTerm context (Identifier "negate") operandType dict [operandType] operandType
                    pure (Application Explicit method elabOperand, operandType)
                | otherwise -> primitiveNegation IntNeg PTInt
  where
    negClass = Identifier "Neg"

{- | elaborates a binary operator using primitive types or class instances.
aliases are normalized before selection and the result keeps the resolved type.
-}
numericBinary :: Synthesis -> Context -> Identifier -> Expression -> Expression -> Elab (Expression, Expression)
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
                    appendFunction <- functionOf synthesizeTerm context (Variable (Identifier "append")) [resultType, resultType] resultType
                    pure (Application Explicit (Application Explicit appendFunction elabLeft) elabRight, resultType)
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
                    method <- methodAt synthesizeTerm context (Identifier "==") commonType dictExpr [commonType, commonType] boolType
                    result <- negatedWhen negated (Application Explicit (Application Explicit method elabLeft) elabRight)
                    pure (result, boolType)

    {- \| applies a primitive equality operation and optional negation. -}
    eqPrim negated prim elabLeft elabRight = do
        requireBuiltinData context (primitiveOpType prim)
        result <- negatedWhen negated (Application Explicit (Application Explicit (PrimOp prim) elabLeft) elabRight)
        pure (result, boolType)

    {- \| applies the negation that the program declares, when the operator asks for it. -}
    negatedWhen negated comparison
        | negated = do
            negation <- functionOf synthesizeTerm context (Variable (Identifier "not")) [boolType] boolType
            pure (Application Explicit negation comparison)
        | otherwise = pure comparison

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
                let resultType = if className == "Ord" then boolType else commonType
                method <- methodAt synthesizeTerm context op commonType dict [commonType, commonType] resultType
                pure (Application Explicit (Application Explicit method elabLeft) elabRight, resultType)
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
                    requireBuiltinData context (primitiveOpType primitive)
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

{- | a method of a class at a type, given with its dictionary, the types of its operands and that of its result.
an operator gives the type of its result itself, so the method that the program declares must have it.
-}
methodAt :: Synthesis -> Context -> Identifier -> Expression -> Expression -> [Expression] -> Expression -> Elab Expression
methodAt synthesizeTerm context name carrier dictionary =
    functionOf synthesizeTerm context (Application Instance (Application Implicit (Variable name) carrier) dictionary)

-- | elaborates a function that an operator stands for and requires its type to be the one of the operator.
functionOf :: Synthesis -> Context -> Expression -> [Expression] -> Expression -> Elab Expression
functionOf synthesizeTerm context function operandTypes resultType = do
    (elaborated, functionType) <- synthesizeTerm context function
    unify context functionType (functionTypeOf context operandTypes resultType)
    zonk elaborated

{- | builds the type of a function from the types of its arguments and of its result.
every argument gets a fresh identity that avoids the locals and free variables of the context.
-}
functionTypeOf :: Context -> [Expression] -> Expression -> Expression
functionTypeOf context operandTypes resultType = foldr arrow (const resultType) operandTypes used
  where
    used = Set.unions (Set.fromList (contextLocals context) : map freeVariables (resultType : operandTypes))
    arrow domain rest taken =
        let argument = freshLocalIdentifier (Identifier "_") taken
         in Pi Explicit argument domain (rest (Set.insert argument taken))
