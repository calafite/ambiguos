{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-07
-- modified: 2026-12-26
module CoreTests (testCore) where

import AST (Identifier (..), Literal (..), PrimOp (..), PrimType (..), Visibility (..))
import Core.Check (CoreError (..), check, convertible, infer)
import Core.Syntax (CaseAlt (..), DataDecl (..), GlobalEnv (..), GlobalRef (..), Term (..), emptyGlobalEnv, typeAt, typeSort)
import qualified Data.Map.Strict as Map
import GHC.Float (castWord64ToDouble)
import StandardData (declarationOf, standardData, standardDataOrder)
import Support (assert, floatLiteral)

identityLambda :: Term
identityLambda = Lambda Explicit typeSort (Lambda Explicit (Bound 0) (Bound 0))

identityPi :: Term
identityPi = Pi Explicit typeSort (Pi Explicit (Bound 0) (Bound 1))

int :: Term
int = PrimitiveType PTInt

equalityAt :: Integer -> Integer -> Term
equalityAt left right =
    Application Explicit (Application Explicit (Application Explicit Identity int) (Literal (LitInt left))) (Literal (LitInt right))

reflexivityProof :: Term
reflexivityProof = Application Explicit (Application Explicit Reflexivity int) (Literal (LitInt 1))

allPrimOps :: [PrimOp]
allPrimOps =
    [ IntAdd
    , IntSub
    , IntMul
    , IntDiv
    , IntMod
    , IntPow
    , IntNeg
    , IntEq
    , IntNeq
    , IntLt
    , IntLe
    , IntGt
    , IntGe
    , BoolEq
    , IntFold
    , FloatAdd
    , FloatSub
    , FloatMul
    , FloatDiv
    , FloatNeg
    , FloatEq
    , FloatLt
    , FloatLe
    , FloatGt
    , FloatGe
    , FloatSqrt
    , FloatSin
    , FloatCos
    , FloatExp
    , FloatLog
    , NatToInt
    , IntToFloat
    , FloatToInt
    , FloatTruncate
    , CharEq
    , CharToInt
    , IntToChar
    , StringAppend
    , StringLength
    , StringEq
    , StringIndex
    , StringSlice
    , StringToList
    , ListToString
    , ArrayNew
    , ArrayLength
    , ArrayGet
    , ArraySet
    , IntToString
    , FloatToString
    , CharToString
    , IOPure
    , IOBind
    , IOPutStr
    , IOPutStrLn
    , IOGetLine
    , IOReadFile
    , IOWriteFile
    ]

signatureEnv :: GlobalEnv
signatureEnv = emptyGlobalEnv{globalDataDeclarations = standardData, globalDataConstructorOrder = standardDataOrder}

wellFormedSignature :: GlobalEnv -> Term -> Bool
wellFormedSignature kernelEnv constant =
    case infer kernelEnv [] constant >>= infer kernelEnv [] of
        Right (Sort level) -> level >= -1
        Right Prop -> True
        _ -> False

testCore :: IO ()
testCore = do
    let env = emptyGlobalEnv
        infers term = infer env [] term
        idName = Identifier "id"
        withId = env{globalTypes = Map.singleton idName identityPi, globalDefinitions = Map.singleton idName identityLambda}

    assert (infers typeSort == Right (typeAt 1)) "Type : Type 1"
    assert (check env [] typeSort (typeAt 1) == Right ()) "Type checks against Type 1"
    assert (check env [] typeSort typeSort == Left (TypeMismatch typeSort (typeAt 1))) "Type : Type must fail"
    assert (check env [] typeSort (typeAt 2) == Left (TypeMismatch (typeAt 2) (typeAt 1))) "Type : Type 2 must fail, universes are not cumulative"
    assert (check env [] Void (typeAt 1) == Left (TypeMismatch (typeAt 1) typeSort)) "Void : Type 1 must fail, a type of one universe is not a type of another"
    assert (check env [] Prop (typeAt 1) == Left (TypeMismatch (typeAt 1) typeSort)) "Prop : Type 1 must fail, Prop lives in Type only"

    assert (infers identityLambda == Right identityPi) "identity lambda infers its dependent Pi"
    assert (check env [] identityLambda identityPi == Right ()) "identity lambda checks against its type"

    assert
        (infers (Application Explicit identityLambda int) == Right (Pi Explicit int int))
        "identity applied to Int has type Int -> Int"
    assert
        (infers (Application Explicit (Application Explicit identityLambda int) (Literal (LitInt 3))) == Right int)
        "fully applied identity returns Int"
    assert
        (infers (Application Explicit (Lambda Explicit typeSort (Bound 0)) int) == Right typeSort)
        "type-level identity applied to Int has sort Type"

    assert
        (infers (Application Implicit identityLambda int) == Left (VisibilityMismatch Explicit Implicit))
        "visibility mismatch is rejected"

    assert (infers (Let typeSort int (Bound 0)) == Right typeSort) "let infers through substitution"

    assert (convertible withId (Global (DefinitionRef idName)) identityLambda == Right True) "delta unfolds a global definition"
    assert
        (convertible withId (Application Explicit (Application Explicit (Global (DefinitionRef idName)) int) (Literal (LitInt 1))) (Literal (LitInt 1)) == Right True)
        "delta and beta reduce a global application"
    assert
        (convertible withId (Application Explicit (Application Explicit (Global (DefinitionRef idName)) int) (Application Explicit (Application Explicit (Global (DefinitionRef idName)) int) (Literal (LitInt 1)))) (Literal (LitInt 1)) == Right True)
        "nested delta-beta reduction unfolds all occurrences"
    assert
        (convertible env (Literal (floatLiteral (0 / 0))) (Literal (floatLiteral (0 / 0))) == Right True)
        "NaN is convertible with NaN"
    assert (convertible withId int (PrimitiveType PTFloat) == Right False) "distinct primitive types differ"

    let loop = Identifier "loop"
        looping = withId{globalDefinitions = Map.insert loop (Global (DefinitionRef loop)) (globalDefinitions withId)}
    assert (convertible looping (Global (DefinitionRef loop)) (Global (DefinitionRef loop)) == Right True) "a self-referential global stays neutral"

    assert (infers (Bound 0) == Left (UnboundBound 0)) "unbound index"
    assert (infers (Global (DefinitionRef (Identifier "missing"))) == Left (UnboundGlobal (DefinitionRef (Identifier "missing")))) "unbound global"

    assert (infers reflexivityProof == Right (equalityAt 1 1)) "Refl Int 1 : Id Int 1 1"
    assert (check env [] reflexivityProof (equalityAt 1 1) == Right ()) "Refl checks at Id Int 1 1"
    assert (check env [] reflexivityProof (equalityAt 1 2) == Left (TypeMismatch (equalityAt 1 2) (equalityAt 1 1))) "Refl rejected at Id Int 1 2"

    assert (all (wellFormedSignature signatureEnv . PrimitiveOp) allPrimOps) "every primitive operation has a well-formed type"
    assert (all (wellFormedSignature signatureEnv) [Identity, Reflexivity, J, Abort]) "built-in constants have well-formed types"
    assert (infers Void == Right typeSort) "Void is a type"

    let arrayOf = Application Explicit (PrimitiveType PTArray)
        applyAll = foldl (\function (visibility, argument) -> Application visibility function argument)
        newInts = applyAll (PrimitiveOp ArrayNew) [(Implicit, int), (Explicit, Literal (LitInt 3)), (Explicit, Literal (LitInt 7))]
        setWith replacement = applyAll (PrimitiveOp ArraySet) [(Implicit, int), (Explicit, newInts), (Explicit, Literal (LitInt 0)), (Explicit, replacement)]
    assert (infers (PrimitiveType PTArray) == Right (Pi Explicit typeSort typeSort)) "Array has the kind Type -> Type"
    assert (infers (PrimitiveOp ArrayNew) == Right (Pi Implicit typeSort (Pi Explicit int (Pi Explicit (Bound 1) (arrayOf (Bound 2)))))) "ArrayNew has its exact type"
    assert (infers newInts == Right (arrayOf int)) "a new array has the array type"
    assert (infers (applyAll (PrimitiveOp ArrayLength) [(Implicit, int), (Explicit, newInts)]) == Right int) "the length is an Int"
    assert (infers (applyAll (PrimitiveOp ArrayGet) [(Implicit, int), (Explicit, newInts), (Explicit, Literal (LitInt 1))]) == Right int) "an element has the element type"
    assert (infers (setWith (Literal (LitInt 9))) == Right (arrayOf int)) "an update keeps the array type"
    assert (infers (setWith (Literal (LitChar 'c'))) /= Right (arrayOf int)) "an update of the wrong element type is rejected"

    let natRef = DataRef (Identifier "Nat")
        natType = Global natRef
        zeroRef = ConstructorRef (Identifier "Nat") (Identifier "Zero")
        succRef = ConstructorRef (Identifier "Nat") (Identifier "Succ")
        zeroTerm = Global zeroRef
        succTerm arg = Application Explicit (Global succRef) arg
        natDecl =
            DataDecl
                typeSort
                0
                (Map.fromList [(Identifier "Zero", natType), (Identifier "Succ", Pi Explicit natType natType)])
        addName = Identifier "addition"
        addType = Pi Explicit natType (Pi Explicit natType natType)
        addCall left right = Application Explicit (Application Explicit (Global (DefinitionRef addName)) left) right
        addBody =
            Lambda
                Explicit
                natType
                ( Lambda
                    Explicit
                    natType
                    ( Case
                        (Bound 1)
                        (Lambda Explicit natType natType)
                        [ ConstructorAlt zeroRef 0 (Bound 0)
                        , ConstructorAlt succRef 1 (succTerm (addCall (Bound 0) (Bound 1)))
                        ]
                    )
                )
        addEnv =
            emptyGlobalEnv
                { globalDataDeclarations = Map.singleton (Identifier "Nat") natDecl
                , globalTypes = Map.singleton addName addType
                , globalDefinitions = Map.singleton addName addBody
                }
    assert
        (convertible addEnv (addCall (succTerm (Bound 0)) zeroTerm) (succTerm (addCall (Bound 0) zeroTerm)) == Right True)
        "addition reduces one step on Succ of neutral"
    assert
        (convertible addEnv (addCall (Bound 0) zeroTerm) zeroTerm == Right False)
        "stuck recursive addition fails conversion without exhausting fuel"

    -- bitwise Float equality in Core.Check
    let floatType = PrimitiveType PTFloat
        negZero = Literal (floatLiteral (-0.0))
        posZero = Literal (floatLiteral 0.0)
        nanFloat = Literal (floatLiteral (castWord64ToDouble 0x7FF8000000000000))
        floatId l r = Application Explicit (Application Explicit (Application Explicit Identity floatType) l) r
        reflNegZero = Application Explicit (Application Explicit Reflexivity floatType) negZero
    assert (convertible env negZero posZero == Right False) "negative zero and positive zero are not convertible"
    assert (convertible env nanFloat nanFloat == Right True) "NaN remains convertible with NaN"
    assert
        ( case check env [] reflNegZero (floatId negZero posZero) of
            Left (TypeMismatch _ _) -> True
            _ -> False
        )
        "Refl Float (-0.0) cannot prove Id Float (-0.0) 0.0"

    -- built-in DataRef kind checks
    assert (infer env [] (Literal (LitString "hi")) == Left (UnboundGlobal (DataRef (Identifier "List")))) "LitString requires List in env"
    let badListEnv =
            env
                { globalDataDeclarations = Map.singleton (Identifier "List") (DataDecl typeSort 0 Map.empty)
                , globalDataConstructorOrder = Map.singleton (Identifier "List") [Identifier "[]", Identifier ":"]
                }
    assert (infer badListEnv [] (Literal (LitString "hi")) == Left (NonstandardData (Identifier "List"))) "LitString rejects List with wrong kind"
    assert (infer env [] (PrimitiveOp IntAdd) /= Left (UnboundGlobal (DataRef (Identifier "Bool")))) "IntAdd works in minimal env without Bool"
    assert (infer env [] (PrimitiveOp NatToInt) == Left (UnboundGlobal (DataRef (Identifier "Nat")))) "NatToInt requires Nat in env"
    assert (infer env [] (PrimitiveOp IntEq) == Left (UnboundGlobal (DataRef (Identifier "Bool")))) "IntEq requires Bool in env"
    assert (infer env [] (PrimitiveOp StringIndex) == Left (UnboundGlobal (DataRef (Identifier "List")))) "StringIndex requires List and Maybe in env"
    let listOnlyEnv =
            env
                { globalDataDeclarations = Map.singleton (Identifier "List") (declarationOf "List")
                , globalDataConstructorOrder = Map.singleton (Identifier "List") [Identifier "[]", Identifier ":"]
                }
    assert (infer listOnlyEnv [] (PrimitiveOp StringIndex) == Left (UnboundGlobal (DataRef (Identifier "Maybe")))) "StringIndex rejects missing Maybe"
    assert (infer env [] (ByRun (Literal (LitInt 1))) == Left (UnboundGlobal (DataRef (Identifier "Bool")))) "ByRun requires Bool in env"
    let boolNoTrueEnv =
            env
                { globalDataDeclarations = Map.singleton (Identifier "Bool") (DataDecl typeSort 0 Map.empty)
                , globalDataConstructorOrder = Map.singleton (Identifier "Bool") [Identifier "False", Identifier "True"]
                }
    assert
        (infer boolNoTrueEnv [] (ByRun (Literal (LitInt 1))) == Left (NonstandardData (Identifier "Bool")))
        "ByRun requires Bool.True in env"

    -- List constructor reduction in literal case and index checking in constructor case
    let listDecl =
            DataDecl
                (Pi Explicit typeSort typeSort)
                1
                ( Map.fromList
                    [ (Identifier "[]", Pi Implicit typeSort (Application Explicit (Global (DataRef (Identifier "List"))) (Bound 0)))
                    , (Identifier ":", Pi Implicit typeSort (Pi Explicit (Bound 0) (Pi Explicit (Application Explicit (Global (DataRef (Identifier "List"))) (Bound 1)) (Application Explicit (Global (DataRef (Identifier "List"))) (Bound 2)))))
                    ]
                )
        nilChar = Application Implicit (Global (ConstructorRef (Identifier "List") (Identifier "[]"))) (PrimitiveType PTChar)
        consChar c rest = Application Explicit (Application Explicit (Application Implicit (Global (ConstructorRef (Identifier "List") (Identifier ":"))) (PrimitiveType PTChar)) (Literal (LitChar c))) rest
        strType = Application Explicit (Global (DataRef (Identifier "List"))) (PrimitiveType PTChar)
        strCase s = Case s (Lambda Explicit strType int) [LiteralAlt (LitString "") (Literal (LitInt 1)), LiteralAlt (LitString "hi") (Literal (LitInt 2)), DefaultAlt (Literal (LitInt 3))]
        listEnv =
            env
                { globalDataDeclarations = Map.singleton (Identifier "List") listDecl
                , globalDataConstructorOrder = Map.singleton (Identifier "List") [Identifier "[]", Identifier ":"]
                }
    assert (convertible listEnv (strCase nilChar) (Literal (LitInt 1)) == Right True) "List [] reduces in string literal case"
    assert (convertible listEnv (strCase (consChar 'h' (consChar 'i' nilChar))) (Literal (LitInt 2)) == Right True) "nested List (:) reduces in string literal case"

    let vecRef = DataRef (Identifier "Vec")
        boolRef = DataRef (Identifier "Bool")
        vecEnv =
            emptyGlobalEnv
                { globalDataDeclarations =
                    Map.fromList
                        [ (Identifier "Nat", natDecl)
                        , (Identifier "Bool", DataDecl typeSort 0 (Map.singleton (Identifier "True") (Global boolRef)))
                        , (Identifier "Vec", DataDecl (Pi Explicit typeSort (Pi Explicit natType typeSort)) 1 (Map.singleton (Identifier "VNil") (Pi Explicit typeSort (Application Explicit (Application Explicit (Global vecRef) (Bound 0)) zeroTerm))))
                        ]
                , globalTypes = Map.singleton (Identifier "badVec") (Application Explicit (Application Explicit (Global vecRef) int) (Global (ConstructorRef (Identifier "Bool") (Identifier "True"))))
                }
        badVecCase =
            Case
                (Global (DefinitionRef (Identifier "badVec")))
                (Lambda Explicit natType (Lambda Explicit (Application Explicit (Application Explicit (Global vecRef) int) (Bound 0)) int))
                [ConstructorAlt (ConstructorRef (Identifier "Vec") (Identifier "VNil")) 0 (Literal (LitInt 0))]
    assert
        ( case infer vecEnv [] badVecCase of
            Left (TypeMismatch _ _) -> True
            _ -> False
        )
        "constructor case rejects ill-typed family index in scrutinee type"
