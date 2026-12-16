{-# LANGUAGE OverloadedStrings #-}

module CoreTests (testCore) where

import AST (Identifier (..), Literal (..), PrimOp (..), PrimType (..), Visibility (..))
import Core.Check (CoreError (..), check, convertible, infer)
import Core.Syntax (CaseAlt (..), DataDecl (..), GlobalEnv (..), GlobalRef (..), Term (..), emptyGlobalEnv)
import qualified Data.Map.Strict as Map
import Support (assert)

identityLambda :: Term
identityLambda = Lambda Explicit (Sort (-1)) (Lambda Explicit (Bound 0) (Bound 0))

identityPi :: Term
identityPi = Pi Explicit (Sort (-1)) (Pi Explicit (Bound 0) (Bound 1))

int :: Term
int = PrimitiveType PTInt

equalityAt :: Integer -> Integer -> Term
equalityAt left right =
    Application Explicit (Application Explicit (Application Explicit Identity int) (Literal (LitInt left))) (Literal (LitInt right))

reflexivityProof :: Term
reflexivityProof = Application Explicit (Application Explicit Reflexivity int) (Literal (LitInt 1))

allPrimOps :: [PrimOp]
allPrimOps =
    [ IntAdd, IntSub, IntMul, IntDiv, IntMod, IntPow, IntNeg
    , IntEq, IntNeq, IntLt, IntLe, IntGt, IntGe, BoolEq
    , IntFold
    , FloatAdd, FloatSub, FloatMul, FloatDiv, FloatNeg
    , FloatEq, FloatLt, FloatLe, FloatGt, FloatGe, FloatSqrt, FloatSin, FloatCos, FloatExp, FloatLog
    , NatToInt, IntToFloat, FloatToInt, FloatTruncate
    , CharEq, CharToInt, IntToChar
    , StringAppend, StringLength, StringEq, StringIndex, StringSlice
    , StringToList, ListToString
    , ArrayNew, ArrayLength, ArrayGet, ArraySet
    , IntToString, FloatToString, CharToString
    , IOPure, IOBind, IOPutStr, IOPutStrLn, IOGetLine, IOReadFile, IOWriteFile
    ]

signatureEnv :: GlobalEnv
signatureEnv =
    emptyGlobalEnv
        { globalDataDeclarations =
            Map.fromList
                [ (Identifier "Nat", DataDecl (Sort (-1)) 0 Map.empty)
                , (Identifier "Bool", DataDecl (Sort (-1)) 0 Map.empty)
                , (Identifier "Unit", DataDecl (Sort (-1)) 0 Map.empty)
                , (Identifier "List", DataDecl (Pi Explicit (Sort (-1)) (Sort (-1))) 1 Map.empty)
                , (Identifier "Maybe", DataDecl (Pi Explicit (Sort (-1)) (Sort (-1))) 1 Map.empty)
                ]
        }

wellFormedSignature :: GlobalEnv -> Term -> Bool
wellFormedSignature kernelEnv constant =
    case infer kernelEnv [] constant >>= infer kernelEnv [] of
        Right (Sort level) -> level >= -1
        _ -> False

testCore :: IO ()
testCore = do
    let env = emptyGlobalEnv
        infers term = infer env [] term
        idName = Identifier "id"
        withId = env{globalTypes = Map.singleton idName identityPi, globalDefinitions = Map.singleton idName identityLambda}

    assert (infers (Sort (-1)) == Right (Sort 0)) "Type : Type 0"
    assert (check env [] (Sort (-1)) (Sort 0) == Right ()) "Type checks against Type 0"
    assert (check env [] (Sort (-1)) (Sort (-1)) == Left (TypeMismatch (Sort (-1)) (Sort 0))) "Type : Type must fail"

    assert (infers identityLambda == Right identityPi) "identity lambda infers its dependent Pi"
    assert (check env [] identityLambda identityPi == Right ()) "identity lambda checks against its type"

    assert (infers (Application Explicit identityLambda int) == Right (Pi Explicit int int))
        "identity applied to Int has type Int -> Int"
    assert (infers (Application Explicit (Application Explicit identityLambda int) (Literal (LitInt 3))) == Right int)
        "fully applied identity returns Int"
    assert (infers (Application Explicit (Lambda Explicit (Sort (-1)) (Bound 0)) int) == Right (Sort (-1)))
        "type-level identity applied to Int has sort Type"

    assert (infers (Application Implicit identityLambda int) == Left (VisibilityMismatch Explicit Implicit))
        "visibility mismatch is rejected"

    assert (infers (Let (Sort (-1)) int (Bound 0)) == Right (Sort (-1))) "let infers through substitution"

    assert (convertible withId (Global (DefinitionRef idName)) identityLambda == Right True) "delta unfolds a global definition"
    assert (convertible withId (Application Explicit (Application Explicit (Global (DefinitionRef idName)) int) (Literal (LitInt 1))) (Literal (LitInt 1)) == Right True)
        "delta and beta reduce a global application"
    assert (convertible withId (Application Explicit (Application Explicit (Global (DefinitionRef idName)) int) (Application Explicit (Application Explicit (Global (DefinitionRef idName)) int) (Literal (LitInt 1)))) (Literal (LitInt 1)) == Right True)
        "nested delta-beta reduction unfolds all occurrences"
    assert (convertible env (Literal (LitFloat (0 / 0))) (Literal (LitFloat (0 / 0))) == Right True)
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
    assert (infers Void == Right (Sort (-1))) "Void is a type"

    let arrayOf = Application Explicit (PrimitiveType PTArray)
        applyAll = foldl (\function (visibility, argument) -> Application visibility function argument)
        newInts = applyAll (PrimitiveOp ArrayNew) [(Implicit, int), (Explicit, Literal (LitInt 3)), (Explicit, Literal (LitInt 7))]
        setWith replacement = applyAll (PrimitiveOp ArraySet) [(Implicit, int), (Explicit, newInts), (Explicit, Literal (LitInt 0)), (Explicit, replacement)]
    assert (infers (PrimitiveType PTArray) == Right (Pi Explicit (Sort (-1)) (Sort (-1)))) "Array has the kind Type -> Type"
    assert (infers (PrimitiveOp ArrayNew) == Right (Pi Implicit (Sort (-1)) (Pi Explicit int (Pi Explicit (Bound 1) (arrayOf (Bound 2)))))) "ArrayNew has its exact type"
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
                (Sort (-1))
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
