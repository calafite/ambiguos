{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-11-16
-- modified: 2026-12-26

module TypeChecker.Primitives (
    primitiveTypes,
    primitiveValues,
    primitiveTypeArity,
    primitiveOpType,
    isPathConstant,
    pathSignature,
    axiomSignature,
    accessSignature,
    lowestTypeSort,
    propositionSort,
    numericOperator,
    numericOperators,
    numericKind,
    numericPrimitive,
    coerceNumeric,
) where

import AST (
    AccessConstant (..),
    AxiomConstant (..),
    Expression (..),
    Identifier (..),
    PrimOp (..),
    PrimType (..),
    QuotientConstant (..),
    UniverseLevel (..),
    Visibility (..),
 )
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import SourceResolution (resolveExpression)

primitiveBindings :: [(Identifier, PrimOp)]
primitiveBindings =
    [ (Identifier "primNatToInt", NatToInt)
    , (Identifier "primIntAdd", IntAdd)
    , (Identifier "primIntSub", IntSub)
    , (Identifier "primIntMul", IntMul)
    , (Identifier "primIntPow", IntPow)
    , (Identifier "primIntDiv", IntDiv)
    , (Identifier "primIntMod", IntMod)
    , (Identifier "primIntNeg", IntNeg)
    , (Identifier "primIntEq", IntEq)
    , (Identifier "primIntNeq", IntNeq)
    , (Identifier "primIntLt", IntLt)
    , (Identifier "primIntLe", IntLe)
    , (Identifier "primIntGt", IntGt)
    , (Identifier "primIntGe", IntGe)
    , (Identifier "primBoolEq", BoolEq)
    , (Identifier "primIntFold", IntFold)
    , (Identifier "primFloatAdd", FloatAdd)
    , (Identifier "primFloatSub", FloatSub)
    , (Identifier "primFloatMul", FloatMul)
    , (Identifier "primFloatDiv", FloatDiv)
    , (Identifier "primFloatNeg", FloatNeg)
    , (Identifier "primFloatEq", FloatEq)
    , (Identifier "primFloatLt", FloatLt)
    , (Identifier "primFloatLe", FloatLe)
    , (Identifier "primFloatGt", FloatGt)
    , (Identifier "primFloatGe", FloatGe)
    , (Identifier "primFloatTruncate", FloatTruncate)
    , (Identifier "primFloatSqrt", FloatSqrt)
    , (Identifier "primFloatSin", FloatSin)
    , (Identifier "primFloatCos", FloatCos)
    , (Identifier "primFloatExp", FloatExp)
    , (Identifier "primFloatLog", FloatLog)
    , (Identifier "primStringAppend", StringAppend)
    , (Identifier "primStringEq", StringEq)
    , (Identifier "primStringLength", StringLength)
    , (Identifier "primStringIndex", StringIndex)
    , (Identifier "primStringSlice", StringSlice)
    , (Identifier "primStringToList", StringToList)
    , (Identifier "primListToString", ListToString)
    , (Identifier "primArrayNew", ArrayNew)
    , (Identifier "primArrayLength", ArrayLength)
    , (Identifier "primArrayGet", ArrayGet)
    , (Identifier "primArraySet", ArraySet)
    , (Identifier "primCharEq", CharEq)
    , (Identifier "primCharToInt", CharToInt)
    , (Identifier "primIntToChar", IntToChar)
    , (Identifier "primIntToFloat", IntToFloat)
    , (Identifier "primFloatToInt", FloatToInt)
    , (Identifier "primIntToString", IntToString)
    , (Identifier "primFloatToString", FloatToString)
    , (Identifier "primCharToString", CharToString)
    , (Identifier "primIOPure", IOPure)
    , (Identifier "primIOBind", IOBind)
    , (Identifier "primIOPutStr", IOPutStr)
    , (Identifier "primIOPutStrLn", IOPutStrLn)
    , (Identifier "primIOGetLine", IOGetLine)
    , (Identifier "primIOReadFile", IOReadFile)
    , (Identifier "primIOWriteFile", IOWriteFile)
    ]

primitiveTypes :: Map Identifier Expression
primitiveTypes =
    Map.union
        (Map.fromList [(Identifier name, primitiveTypeArity) | name <- ["IO", "Array"]])
        (Map.fromList [(name, primitiveOpType operation) | (name, operation) <- primitiveBindings])

{- | provides a typed parameter for primitive type constructors.
the binder identity is fixed before any context stores this reusable signature.
-}
primitiveTypeArity :: Expression
primitiveTypeArity = resolveExpression (Pi Explicit (Identifier "_") (Universe TypeLevel) (Universe TypeLevel))

primitiveValues :: Map Identifier Expression
primitiveValues =
    Map.union
        (Map.fromList [(Identifier "IO", PrimType PTIO), (Identifier "Array", PrimType PTArray)])
        (Map.fromList [(name, PrimOp operation) | (name, operation) <- primitiveBindings])

{- | returns a primitive operation type with stable local telescope ids.
the same operation always carries the same resolved binders for lookup.
-}
primitiveOpType :: PrimOp -> Expression
primitiveOpType = resolveExpression . primitiveOpTypeRaw

{- | constructs the source-shaped type for one primitive operation.
the public wrapper resolves every binder before the type is used semantically.
-}
primitiveOpTypeRaw :: PrimOp -> Expression
primitiveOpTypeRaw operation = case operation of
    NatToInt -> unary (Variable (Identifier "Nat")) (PrimType PTInt)
    IntNeg -> unary (PrimType PTInt) (PrimType PTInt)
    FloatNeg -> unary (PrimType PTFloat) (PrimType PTFloat)
    IntAdd -> binary (PrimType PTInt) (PrimType PTInt) (PrimType PTInt)
    IntSub -> binary (PrimType PTInt) (PrimType PTInt) (PrimType PTInt)
    IntMul -> binary (PrimType PTInt) (PrimType PTInt) (PrimType PTInt)
    IntPow -> binary (PrimType PTInt) (PrimType PTInt) (PrimType PTInt)
    IntDiv -> binary (PrimType PTInt) (PrimType PTInt) (PrimType PTInt)
    IntMod -> binary (PrimType PTInt) (PrimType PTInt) (PrimType PTInt)
    IntEq -> binary (PrimType PTInt) (PrimType PTInt) (Variable (Identifier "Bool"))
    IntNeq -> binary (PrimType PTInt) (PrimType PTInt) (Variable (Identifier "Bool"))
    IntLt -> binary (PrimType PTInt) (PrimType PTInt) (Variable (Identifier "Bool"))
    IntLe -> binary (PrimType PTInt) (PrimType PTInt) (Variable (Identifier "Bool"))
    IntGt -> binary (PrimType PTInt) (PrimType PTInt) (Variable (Identifier "Bool"))
    IntGe -> binary (PrimType PTInt) (PrimType PTInt) (Variable (Identifier "Bool"))
    BoolEq -> binary (Variable (Identifier "Bool")) (Variable (Identifier "Bool")) (Variable (Identifier "Bool"))
    FloatAdd -> binary (PrimType PTFloat) (PrimType PTFloat) (PrimType PTFloat)
    FloatSub -> binary (PrimType PTFloat) (PrimType PTFloat) (PrimType PTFloat)
    FloatMul -> binary (PrimType PTFloat) (PrimType PTFloat) (PrimType PTFloat)
    FloatDiv -> binary (PrimType PTFloat) (PrimType PTFloat) (PrimType PTFloat)
    FloatEq -> binary (PrimType PTFloat) (PrimType PTFloat) (Variable (Identifier "Bool"))
    FloatLt -> binary (PrimType PTFloat) (PrimType PTFloat) (Variable (Identifier "Bool"))
    FloatLe -> binary (PrimType PTFloat) (PrimType PTFloat) (Variable (Identifier "Bool"))
    FloatGt -> binary (PrimType PTFloat) (PrimType PTFloat) (Variable (Identifier "Bool"))
    FloatGe -> binary (PrimType PTFloat) (PrimType PTFloat) (Variable (Identifier "Bool"))
    StringAppend -> binary charList charList charList
    StringEq -> binary charList charList (Variable (Identifier "Bool"))
    CharEq -> binary (PrimType PTChar) (PrimType PTChar) (Variable (Identifier "Bool"))
    IntToFloat -> unary (PrimType PTInt) (PrimType PTFloat)
    FloatToInt -> unary (PrimType PTFloat) (PrimType PTInt)
    FloatTruncate -> unary (PrimType PTFloat) (PrimType PTInt)
    CharToInt -> unary (PrimType PTChar) (PrimType PTInt)
    IntToChar -> unary (PrimType PTInt) (PrimType PTChar)
    StringLength -> unary charList (PrimType PTInt)
    StringToList -> unary charList charList
    ListToString -> unary charList charList
    IntToString -> unary (PrimType PTInt) charList
    FloatToString -> unary (PrimType PTFloat) charList
    CharToString -> unary (PrimType PTChar) charList
    FloatSqrt -> unary (PrimType PTFloat) (PrimType PTFloat)
    FloatSin -> unary (PrimType PTFloat) (PrimType PTFloat)
    FloatCos -> unary (PrimType PTFloat) (PrimType PTFloat)
    FloatExp -> unary (PrimType PTFloat) (PrimType PTFloat)
    FloatLog -> unary (PrimType PTFloat) (PrimType PTFloat)
    StringIndex -> binary charList (PrimType PTInt) (Application Explicit (Variable (Identifier "Maybe")) (PrimType PTChar))
    StringSlice -> binary charList (PrimType PTInt) charList
    ArrayNew -> Pi Implicit (Identifier "a") (Universe TypeLevel) (Pi Explicit (Identifier "_") (PrimType PTInt) (Pi Explicit (Identifier "_") (Variable (Identifier "a")) (arrayOf (Variable (Identifier "a")))))
    ArrayLength -> Pi Implicit (Identifier "a") (Universe TypeLevel) (unary (arrayOf (Variable (Identifier "a"))) (PrimType PTInt))
    ArrayGet -> Pi Implicit (Identifier "a") (Universe TypeLevel) (binary (arrayOf (Variable (Identifier "a"))) (PrimType PTInt) (Variable (Identifier "a")))
    ArraySet -> Pi Implicit (Identifier "a") (Universe TypeLevel) (Pi Explicit (Identifier "_") (arrayOf (Variable (Identifier "a"))) (Pi Explicit (Identifier "_") (PrimType PTInt) (Pi Explicit (Identifier "_") (Variable (Identifier "a")) (arrayOf (Variable (Identifier "a"))))))
    IntFold -> Pi Implicit (Identifier "A") (Universe TypeLevel) (Pi Explicit (Identifier "n") (PrimType PTInt) (Pi Explicit (Identifier "z") (Variable (Identifier "A")) (Pi Explicit (Identifier "step") (Pi Explicit (Identifier "_") (PrimType PTInt) (Pi Explicit (Identifier "_") (Variable (Identifier "A")) (Variable (Identifier "A")))) (Variable (Identifier "A")))))
    IOPure ->
        Pi
            Implicit
            (Identifier "a")
            (Universe TypeLevel)
            (Pi Explicit (Identifier "_") (Variable (Identifier "a")) (ioOf (Variable (Identifier "a"))))
    IOBind ->
        Pi
            Implicit
            (Identifier "a")
            (Universe TypeLevel)
            ( Pi
                Implicit
                (Identifier "b")
                (Universe TypeLevel)
                ( Pi
                    Explicit
                    (Identifier "_")
                    (ioOf (Variable (Identifier "a")))
                    ( Pi
                        Explicit
                        (Identifier "_")
                        (Pi Explicit (Identifier "_") (Variable (Identifier "a")) (ioOf (Variable (Identifier "b"))))
                        (ioOf (Variable (Identifier "b")))
                    )
                )
            )
    IOPutStr -> unary charList (ioOf unitType)
    IOPutStrLn -> unary charList (ioOf unitType)
    IOGetLine -> ioOf charList
    IOReadFile -> unary charList (ioOf charList)
    IOWriteFile -> binary charList charList (ioOf unitType)
  where
    unary domain codomain = Pi Explicit (Identifier "_") domain codomain
    binary left right codomain = Pi Explicit (Identifier "_") left (Pi Explicit (Identifier "_") right codomain)
    charList = Application Explicit (Variable (Identifier "List")) (PrimType PTChar)
    unitType = Variable (Identifier "Unit")
    ioOf = Application Explicit (PrimType PTIO)
    arrayOf = Application Explicit (PrimType PTArray)

-- | the lowest type universe, which a type written without a level lives in.
lowestTypeSort :: UniverseLevel
lowestTypeSort = TypeLevel

-- | the sort of propositions, which no type universe contains.
propositionSort :: UniverseLevel
propositionSort = PropLevel

{- | tell whether an expression is one of the constants that take the type they
range over first: the identity type, reflexivity, the path eliminator and the
empty eliminator. the sort of that type decides the sort of their other types,
so none of them has one closed signature.
-}
isPathConstant :: Expression -> Bool
isPathConstant expression = case expression of
    Identity -> True
    Reflexivity -> True
    J -> True
    Abort -> True
    Quotient _ -> True
    _ -> False

{- | the type of a kernel axiom.

propext takes two propositions that imply each other, one proof for each
direction, and returns a proof that they are the same proposition. the two
propositions are implicit and live in the proposition sort, so nothing is
decided by the sort of a type argument and the signature is closed.
-}
axiomSignature :: AxiomConstant -> Expression
axiomSignature constant = case constant of
    AxiomPropext ->
        resolveExpression $
            Pi Implicit (Identifier "p") (Universe propositionSort) $
                Pi Implicit (Identifier "q") (Universe propositionSort) $
                    Pi Explicit (Identifier "_") (Pi Explicit (Identifier "_") (Variable (Identifier "p")) (Variable (Identifier "q"))) $
                        Pi Explicit (Identifier "_") (Pi Explicit (Identifier "_") (Variable (Identifier "q")) (Variable (Identifier "p"))) $
                            Application Explicit (Application Explicit (Application Explicit Identity (Universe propositionSort)) (Variable (Identifier "p"))) (Variable (Identifier "q"))

{- | the type of an accessibility constant.

the carrier type and the result family live in the lowest type universe, and
the relation returns propositions. the unfolding equation states the one-step
unfolding of accessibility recursion with explicit domains on both step lambdas.
-}
accessSignature :: AccessConstant -> Expression
accessSignature constant = resolveExpression $ case constant of
    AccessFix ->
        Pi Explicit aName (Universe lowestTypeSort)
            $ Pi Explicit rName relationType
            $ Pi Explicit cName familyType
            $ Pi Explicit fName stepType
            $ Pi Explicit xName aVar
            $ Pi Explicit hName (accOf aVar rVar xVar)
            $ apply cVar xVar
    AccessFixEq ->
        Pi Explicit aName (Universe lowestTypeSort)
            $ Pi Explicit rName relationType
            $ Pi Explicit cName familyType
            $ Pi Explicit fName stepType
            $ Pi Explicit xName aVar
            $ Pi Explicit hName (accOf aVar rVar xVar)
            $ Pi Explicit kName kType
            $ identityOf (apply cVar xVar) lhs rhs
  where
    aName = Identifier "a"
    rName = Identifier "r"
    cName = Identifier "c"
    fName = Identifier "f"
    xName = Identifier "x"
    yName = Identifier "y"
    hName = Identifier "h"
    kName = Identifier "k"
    ryName = Identifier "ry"
    aVar = Variable aName
    rVar = Variable rName
    cVar = Variable cName
    fVar = Variable fName
    xVar = Variable xName
    yVar = Variable yName
    hVar = Variable hName
    kVar = Variable kName
    ryVar = Variable ryName
    apply = Application Explicit
    relationType = Pi Explicit (Identifier "_") aVar (Pi Explicit (Identifier "_") aVar (Universe propositionSort))
    familyType = Pi Explicit (Identifier "_") aVar (Universe lowestTypeSort)
    stepType =
        Pi Explicit xName aVar
            $ Pi Explicit (Identifier "_") (Pi Explicit yName aVar (Pi Explicit (Identifier "_") (apply (apply rVar yVar) xVar) (apply cVar yVar)))
            $ apply cVar xVar
    accOf carrier relation element = apply (apply (apply (Variable (Identifier "Acc")) carrier) relation) element
    kType = Pi Explicit yName aVar (Pi Explicit (Identifier "_") (apply (apply rVar yVar) xVar) (accOf aVar rVar yVar))
    identityOf domain left right = apply (apply (apply Identity domain) left) right
    lhs = apply (apply (apply (apply (apply (apply (Access AccessFix) aVar) rVar) cVar) fVar) xVar) hVar
    rhs =
        apply
            (apply fVar xVar)
            ( Lambda Explicit yName (Just aVar)
                $ Lambda Explicit ryName (Just (apply (apply rVar yVar) xVar))
                $ apply (apply (apply (apply (apply (apply (Access AccessFix) aVar) rVar) cVar) fVar) yVar) (apply (apply kVar yVar) ryVar)
            )

{- | the signature of a path constant over a type of the given sort.

the identity type is a proposition whatever the sort of the type it ranges over.
the path eliminator and the empty eliminator return a value of any sort, so
their motive or result sort is a second level, given by the caller. an
expression that is not a path constant has no signature.
-}
pathSignature :: Expression -> UniverseLevel -> UniverseLevel -> Maybe Expression
pathSignature constant domainLevel resultLevel = case constant of
    Identity -> Just identitySignature
    Reflexivity -> Just reflexivitySignature
    J -> Just eliminatorSignature
    Abort -> Just emptySignature
    Quotient quotientConstant -> Just (quotientSignature quotientConstant domainLevel resultLevel)
    _ -> Nothing
  where
    domainName = Identifier "A"
    domainVariable = Variable domainName
    identityOf left right = Application Explicit (Application Explicit (Application Explicit Identity domainVariable) (Variable left)) (Variable right)
    identitySignature =
        resolveExpression $
            Pi Explicit domainName (Universe domainLevel) $
                Pi Explicit (Identifier "_") domainVariable $
                    Pi Explicit (Identifier "_") domainVariable (Universe propositionSort)
    reflexivitySignature =
        resolveExpression $
            Pi Explicit domainName (Universe domainLevel) $
                Pi Explicit (Identifier "x") domainVariable $
                    identityOf (Identifier "x") (Identifier "x")
    eliminatorSignature =
        resolveExpression $
            Pi Explicit domainName (Universe domainLevel) $
                Pi Explicit (Identifier "x") domainVariable $
                    Pi Explicit (Identifier "P") motiveType $
                        Pi Explicit (Identifier "d") baseCaseType $
                            Pi Explicit (Identifier "y") domainVariable $
                                Pi Explicit (Identifier "p") (identityOf (Identifier "x") (Identifier "y")) codomainType
    motiveType =
        Pi Explicit (Identifier "y") domainVariable $
            Pi Explicit (Identifier "_") (identityOf (Identifier "x") (Identifier "y")) (Universe resultLevel)
    baseCaseType =
        Application
            Explicit
            (Application Explicit (Variable (Identifier "P")) (Variable (Identifier "x")))
            (Application Explicit (Application Explicit Reflexivity domainVariable) (Variable (Identifier "x")))
    codomainType = Application Explicit (Application Explicit (Variable (Identifier "P")) (Variable (Identifier "y"))) (Variable (Identifier "p"))
    emptySignature =
        resolveExpression $
            Pi Explicit domainName (Universe domainLevel) $
                Pi Explicit (Identifier "_") VoidType domainVariable

{- | the signature of a quotient constant over a carrier of the given sort.

the carrier is a type of a universe or a proposition, and a quotient lives in
the sort of its carrier, so a quotient of a proposition is a proposition. the relation returns propositions. a lift
returns a value of a type of the second sort, given by the caller, and its
respect proof says that the function sends related elements to identical
results. the induction principle returns proofs only. soundness identifies the
classes of two related elements.
-}
quotientSignature :: QuotientConstant -> UniverseLevel -> UniverseLevel -> Expression
quotientSignature constant carrierLevel targetLevel = resolveExpression $ case constant of
    QuotientType ->
        Pi Explicit carrierName (Universe carrierLevel) $
            Pi Explicit relationName relationType (Universe carrierLevel)
    QuotientMake ->
        Pi Explicit carrierName (Universe carrierLevel) $
            Pi Explicit relationName relationType $
                Pi Explicit elementName carrierVariable (quotientType carrierVariable relationVariable)
    QuotientLift ->
        Pi Explicit carrierName (Universe carrierLevel) $
            Pi Explicit relationName relationType $
                Pi Explicit targetName (Universe targetLevel) $
                    Pi Explicit functionName (Pi Explicit (Identifier "_") carrierVariable targetVariable) $
                        Pi Explicit respectName respectType $
                            Pi Explicit classVariableName (quotientType carrierVariable relationVariable) targetVariable
    QuotientInduction ->
        Pi Explicit carrierName (Universe carrierLevel) $
            Pi Explicit relationName relationType $
                Pi Explicit motiveName motiveType $
                    Pi Explicit functionName inductionCase $
                        Pi Explicit classVariableName (quotientType carrierVariable relationVariable) (apply (Variable motiveName) (Variable classVariableName))
    QuotientSound ->
        Pi Explicit carrierName (Universe carrierLevel) $
            Pi Explicit relationName relationType $
                Pi Explicit elementName carrierVariable $
                    Pi Explicit otherName carrierVariable $
                        Pi Explicit respectName (apply (apply relationVariable (Variable elementName)) (Variable otherName)) $
                            identityOf (quotientType carrierVariable relationVariable) (classOf (Variable elementName)) (classOf (Variable otherName))
  where
    carrierName = Identifier "A"
    relationName = Identifier "r"
    elementName = Identifier "a"
    otherName = Identifier "b"
    targetName = Identifier "B"
    functionName = Identifier "f"
    respectName = Identifier "h"
    motiveName = Identifier "P"
    classVariableName = Identifier "q"
    carrierVariable = Variable carrierName
    relationVariable = Variable relationName
    targetVariable = Variable targetName
    apply = Application Explicit
    quotientType carrier relation = apply (apply (Quotient QuotientType) carrier) relation
    classOf element = apply (apply (apply (Quotient QuotientMake) carrierVariable) relationVariable) element
    identityOf ty left right = apply (apply (apply Identity ty) left) right
    relationType =
        Pi Explicit (Identifier "_") carrierVariable $
            Pi Explicit (Identifier "_") carrierVariable (Universe propositionSort)
    respectType =
        Pi Explicit elementName carrierVariable $
            Pi Explicit otherName carrierVariable $
                Pi Explicit (Identifier "p") (apply (apply relationVariable (Variable elementName)) (Variable otherName)) $
                    identityOf targetVariable (apply (Variable functionName) (Variable elementName)) (apply (Variable functionName) (Variable otherName))
    motiveType = Pi Explicit (Identifier "_") (quotientType carrierVariable relationVariable) (Universe propositionSort)
    inductionCase = Pi Explicit elementName carrierVariable (apply (Variable motiveName) (classOf (Variable elementName)))

-- | the operators that the elaborator reads by the types of their operands.
numericOperators :: [Identifier]
numericOperators = map Identifier ["+", "-", "*", "/", "%", "^", "==", "/=", "<", "<=", ">", ">=", "++"]

-- | tell whether an operator is one of them.
numericOperator :: Identifier -> Bool
numericOperator = (`elem` numericOperators)

numericKind :: Expression -> Maybe PrimType
numericKind ty = case ty of
    PrimType p -> Just p
    _ -> Nothing

numericPrimitive :: Identifier -> PrimType -> Maybe PrimOp
numericPrimitive name kind = case (name, kind) of
    (Identifier "+", PTInt) -> Just IntAdd
    (Identifier "-", PTInt) -> Just IntSub
    (Identifier "*", PTInt) -> Just IntMul
    (Identifier "/", PTInt) -> Just IntDiv
    (Identifier "%", PTInt) -> Just IntMod
    (Identifier "^", PTInt) -> Just IntPow
    (Identifier "==", PTInt) -> Just IntEq
    (Identifier "<", PTInt) -> Just IntLt
    (Identifier "<=", PTInt) -> Just IntLe
    (Identifier ">", PTInt) -> Just IntGt
    (Identifier ">=", PTInt) -> Just IntGe
    (Identifier "/=", PTInt) -> Just IntNeq
    (Identifier "==", PTChar) -> Just CharEq
    (Identifier "/=", PTChar) -> Just CharEq
    (Identifier "+", PTFloat) -> Just FloatAdd
    (Identifier "-", PTFloat) -> Just FloatSub
    (Identifier "*", PTFloat) -> Just FloatMul
    (Identifier "/", PTFloat) -> Just FloatDiv
    (Identifier "==", PTFloat) -> Just FloatEq
    (Identifier "<", PTFloat) -> Just FloatLt
    (Identifier "<=", PTFloat) -> Just FloatLe
    (Identifier ">", PTFloat) -> Just FloatGt
    (Identifier ">=", PTFloat) -> Just FloatGe
    (Identifier "/=", PTFloat) -> Just FloatEq
    _ -> Nothing
coerceNumeric :: PrimType -> Expression -> Expression -> Expression
coerceNumeric PTFloat expr (PrimType PTInt) = Application Explicit (PrimOp IntToFloat) expr
coerceNumeric _ expr _ = expr
