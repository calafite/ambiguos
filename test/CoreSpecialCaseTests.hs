{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-08
-- modified: 2026-12-26
module CoreSpecialCaseTests (testCoreSpecialCase) where

import AST (Identifier (..), Literal (..), PrimType (..), Visibility (..))
import Core.Check (CoreError (..), convertible, infer, shift, substituteTop, weakHeadNormalize)
import Core.Syntax (CaseAlt (..), DataDecl (..), GlobalEnv (..), GlobalRef (..), Term (..), emptyGlobalEnv, typeAt, typeSort)
import qualified Data.Map.Strict as Map
import GHC.Float (castWord64ToDouble)
import StandardData (declarationOf)
import Support (assert, floatLiteral)

int, float, char, stringType :: Term
int = PrimitiveType PTInt
float = PrimitiveType PTFloat
char = PrimitiveType PTChar
stringType = Application Explicit (Global (DataRef (Identifier "List"))) char

-- | converts an integer into its core literal form.
lit :: Integer -> Term
lit = Literal . LitInt

-- | applies a core function to one explicit argument.
apply :: Term -> Term -> Term
apply = Application Explicit

-- | builds an application of the core identity type.
identityOf :: Term -> Term -> Term -> Term
identityOf ty left right = apply (apply (apply Identity ty) left) right

environment :: GlobalEnv
environment = emptyGlobalEnv{globalDataDeclarations = Map.singleton (Identifier "List") (declarationOf "List"), globalDataConstructorOrder = Map.singleton (Identifier "List") [Identifier "[]", Identifier ":"]}

-- | runs the core special-case regression tests.
testCoreSpecialCase :: IO ()
testCoreSpecialCase = do
    let infers = infer environment []
        same left right = convertible environment left right == Right True
        intMotive = Lambda Explicit int int
        caseInt scrutinee = Case scrutinee intMotive
        alternatives = [LiteralAlt (LitInt 0) (lit 10), DefaultAlt (lit 20)]
        boxName = Identifier "Box"
        boxConstructor = Identifier "MkBox"
        boxReference = ConstructorRef boxName boxConstructor
        boxValue = Global boxReference
        boxType = Global (DataRef boxName)
        boxEnvironment =
            environment
                { globalDataDeclarations =
                    Map.insert
                        boxName
                        (DataDecl (typeAt 1) 0 (Map.singleton boxConstructor boxType))
                        (globalDataDeclarations environment)
                }
        boxMotive = Lambda Explicit boxType int
        defaultOnlyCase = Case boxValue boxMotive [DefaultAlt (lit 7)]

    -- literals
    assert (infers (caseInt (lit 0) alternatives) == Right (apply intMotive (lit 0))) "a literal case has the motive applied to its scrutinee"
    assert (same (caseInt (lit 0) alternatives) (lit 10) && same (caseInt (lit 5) alternatives) (lit 20)) "a literal case takes the matching branch or the default"
    assert (infers (caseInt (lit 0) (reverse alternatives)) == Left MisplacedDefaultAlternative) "a literal after the default is refused, since the default already fits"
    let stuck = caseInt (Bound 0) alternatives
    assert (either (const False) (\ty -> same ty (Pi Explicit int int)) (infers (Lambda Explicit int stuck))) "a case on a variable checks under a binder"
    assert (weakHeadNormalize environment stuck == Right stuck) "a literal case on a variable stays stuck"
    assert (infer boxEnvironment [] defaultOnlyCase == Right (apply boxMotive boxValue)) "a default-only case has the motive at its scrutinee"
    case weakHeadNormalize boxEnvironment defaultOnlyCase of
        Right reduced -> do
            assert (reduced == lit 7) "a default-only case reduces for a non-list constructor"
            assert
                ( case (infer boxEnvironment [] defaultOnlyCase, infer boxEnvironment [] reduced) of
                    (Right expected, Right actual) -> convertible boxEnvironment expected actual == Right True
                    _ -> False
                )
                "default-only reduction preserves the inferred type"
        Left _ -> assert False "a default-only case normalizes"
    let openIntMotive = Lambda Explicit int (identityOf int (Bound 0) (Bound 0))
        openIntCase =
            Case
                (Bound 0)
                openIntMotive
                [LiteralAlt (LitInt 0) (apply (apply Reflexivity int) (lit 0)), DefaultAlt (apply (apply Reflexivity int) (Bound 0))]
    assert
        ( case infer environment [int] openIntCase of
            Right _ -> True
            Left _ -> False
        )
        "an exact integer pattern refines an open dependent branch"
    let negativeZero = Literal (floatLiteral (-0.0))
        positiveZero = Literal (floatLiteral 0.0)
        floatMotive = Lambda Explicit float (identityOf float (Bound 0) (Bound 0))
        signedZeroCase =
            Case
                negativeZero
                floatMotive
                [ LiteralAlt (floatLiteral 0.0) (apply (apply Reflexivity float) positiveZero)
                , DefaultAlt (apply (apply Reflexivity float) negativeZero)
                ]
        signedZeroType = identityOf float negativeZero negativeZero
    assert
        (case infers signedZeroCase of Right inferredType -> same inferredType signedZeroType; Left _ -> False)
        "a signed-zero literal case has the motive at the scrutinee"
    case weakHeadNormalize environment signedZeroCase of
        Right reduced -> do
            assert (reduced == apply (apply Reflexivity float) negativeZero) "negative zero does not match the positive-zero pattern"
            assert (infer environment [] reduced == Right signedZeroType) "signed-zero reduction preserves the inferred type"
        Left _ -> assert False "a signed-zero case normalizes"
    let failure = infers . caseInt (lit 0)
        floatCase scrutinee = Case scrutinee (Lambda Explicit float int)
        nan = castWord64ToDouble 0x7FF8000000000000
    assert (failure [LiteralAlt (LitInt 0) (lit 10)] == Left (MissingDefaultAlternative int)) "a missing default is reported"
    assert (failure [DefaultAlt (lit 1), DefaultAlt (lit 2)] == Left MultipleDefaultAlternatives) "two defaults are reported"
    assert (failure [LiteralAlt (LitInt 0) (lit 1), LiteralAlt (LitInt 0) (lit 2), DefaultAlt (lit 3)] == Left (DuplicateLiteralAlternative (LitInt 0))) "a duplicate literal is reported"
    assert
        (either (const False) (const True) (infers (floatCase (Literal (floatLiteral 1)) [LiteralAlt (floatLiteral 0) (lit 1), LiteralAlt (floatLiteral (-0.0)) (lit 2), DefaultAlt (lit 3)])))
        "signed-zero patterns do not overlap"
    let nanAlternatives = [LiteralAlt (floatLiteral nan) (lit 1), LiteralAlt (floatLiteral nan) (lit 2), DefaultAlt (lit 3)]
    assert (either (const False) (const True) (infers (floatCase (Literal (floatLiteral 1)) nanAlternatives))) "NaN patterns never overlap"
    assert (same (floatCase (Literal (floatLiteral nan)) nanAlternatives) (lit 3)) "a NaN scrutinee reaches the default"
    assert (same (floatCase (Literal (floatLiteral (-0.0))) [LiteralAlt (floatLiteral 0) (lit 1), DefaultAlt (lit 2)]) (lit 2)) "negative zero does not match positive zero"
    assert (failure [LiteralAlt (LitChar 'a') (lit 1), DefaultAlt (lit 2)] == Left (LiteralAlternativeType (LitChar 'a') int char)) "a pattern of the wrong type is reported"
    assert (failure [DefaultAlt (lit 1), ConstructorAlt (ConstructorRef (Identifier "Nat") (Identifier "Zero")) 0 (lit 1)] == Left (CaseAlternativeForm (ConstructorAlt (ConstructorRef (Identifier "Nat") (Identifier "Zero")) 0 (lit 1)))) "a constructor alternative in a literal case is reported"
    assert (failure [DefaultAlt (lit 1), ReflAlt (lit 1)] == Left (CaseAlternativeForm (ReflAlt (lit 1)))) "a reflexivity alternative in a literal case is reported"
    assert (case failure [LiteralAlt (LitInt 0) (Literal (floatLiteral 1.5)), DefaultAlt (lit 2)] of Left (TypeMismatch _ _) -> True; _ -> False) "a branch of the wrong type is rejected"
    assert (infers (Case (lit 0) (Lambda Implicit int int) alternatives) == Left (CaseMotiveVisibility 0 Explicit Implicit)) "a motive with the wrong visibility is rejected"
    assert (infers (Case (lit 0) (Lambda Explicit float int) alternatives) == Left (CaseMotiveDomain 0 int float)) "a motive with the wrong domain is rejected"
    assert (infers (Case (lit 0) (Lambda Explicit int (lit 1)) alternatives) == Left (CaseMotiveResultNotType (ExpectedSort int))) "a motive that does not return a type is rejected"
    let stringCase scrutinee = Case scrutinee (Lambda Explicit stringType int) [LiteralAlt (LitString "hi") (lit 1), DefaultAlt (lit 2)]
    assert (same (stringCase (Literal (LitString "hi"))) (lit 1) && same (stringCase (Literal (LitString "no"))) (lit 2)) "a string literal case dispatches on literals"
    assert (either (const False) (const True) (infers (stringCase (Literal (LitString "hi"))))) "a string literal case checks despite the List Char type"
    let openCharMotive = Lambda Explicit char (identityOf char (Bound 0) (Bound 0))
        openCharCase =
            Case
                (Bound 0)
                openCharMotive
                [LiteralAlt (LitChar 'x') (apply (apply Reflexivity char) (Literal (LitChar 'x'))), DefaultAlt (apply (apply Reflexivity char) (Bound 0))]
    assert (case infer environment [char] openCharCase of Right _ -> True; Left _ -> False) "an exact character pattern refines an open dependent branch"
    let listNil = Application Implicit (Global (ConstructorRef (Identifier "List") (Identifier "[]"))) char
        listCons character rest = apply (apply (Application Implicit (Global (ConstructorRef (Identifier "List") (Identifier ":"))) char) character) rest
        tailAlias = Identifier "stringTail"
        aliasEnvironment = environment{globalDefinitions = Map.singleton tailAlias listNil}
        aliasedString = listCons (Literal (LitChar 'x')) (Global (DefinitionRef tailAlias))
    assert (convertible aliasEnvironment aliasedString (Literal (LitString "x")) == Right True) "a reducible character list converts to its string literal"
    assert
        (weakHeadNormalize aliasEnvironment (Case aliasedString (Lambda Explicit stringType int) [LiteralAlt (LitString "x") (lit 1), DefaultAlt (lit 2)]) == Right (lit 1))
        "a reducible character list selects its matching string branch"

    -- equality proofs
    let proof = apply (apply Reflexivity int) (lit 1)
        simpleMotive = Lambda Explicit int (Lambda Explicit (identityOf int (lit 1) (Bound 0)) int)
        dependentMotive = Lambda Explicit int (Lambda Explicit (identityOf int (lit 1) (Bound 0)) (identityOf int (lit 1) (Bound 1)))
        reflCase motive scrutinee = Case scrutinee motive
    assert (either (const False) (\ty -> same ty int) (infers (reflCase simpleMotive proof [ReflAlt (lit 5)]))) "an equality case with a simple motive has that motive's type"
    assert (same (reflCase simpleMotive proof [ReflAlt (lit 5)]) (lit 5)) "a closed reflexivity case reduces to its branch"
    assert (either (const False) (\ty -> same ty (identityOf int (lit 1) (lit 1))) (infers (reflCase dependentMotive proof [ReflAlt proof]))) "a dependent equality case returns the identity at the right-hand side"
    assert (same (reflCase dependentMotive proof [ReflAlt proof]) proof) "a dependent reflexivity case reduces"
    assert (infers (reflCase simpleMotive proof []) == Left MissingReflAlternative) "an equality case without a reflexivity alternative is reported"
    assert (infers (reflCase simpleMotive proof [ReflAlt (lit 5), ReflAlt (lit 6)]) == Left DuplicateReflAlternative) "two reflexivity alternatives are reported"
    assert (infers (reflCase simpleMotive proof [ReflAlt (lit 5), LiteralAlt (LitInt 0) (lit 6)]) == Left (CaseAlternativeForm (ReflAlt (lit 5)))) "mixed literal and reflexivity alternatives are reported"
    assert (infers (reflCase simpleMotive (lit 1) [ReflAlt (lit 5)]) == Left (ExpectedDataType int)) "only an identity proof can be eliminated"
    assert (infers (reflCase (Lambda Explicit float (Lambda Explicit float int)) proof [ReflAlt (lit 5)]) == Left (CaseMotiveDomain 0 int float)) "the right-hand side binder must have the identity's type"
    assert (infers (reflCase (Lambda Explicit int (Lambda Explicit int int)) proof [ReflAlt (lit 5)]) == Left (CaseMotiveDomain 1 (identityOf int (lit 1) (Bound 0)) int)) "the proof binder must be the identity"
    assert (infers (reflCase (Lambda Explicit int (Lambda Explicit (identityOf int (lit 1) (Bound 0)) (lit 1))) proof [ReflAlt (lit 5)]) == Left (CaseMotiveResultNotType (ExpectedSort int))) "an equality motive must return a type"
    assert (case infers (reflCase simpleMotive proof [ReflAlt (Literal (floatLiteral 1.5))]) of Left (TypeMismatch _ _) -> True; _ -> False) "a reflexivity branch of the wrong type is rejected"
    let openProof = Case (Bound 0) simpleMotive [ReflAlt (lit 5)]
    assert (either (const False) (\ty -> same ty (Pi Explicit (identityOf int (lit 1) (lit 1)) int)) (infers (Lambda Explicit (identityOf int (lit 1) (lit 1)) openProof))) "an equality case on a variable checks under a binder"
    assert (weakHeadNormalize environment openProof == Right openProof) "an equality case on a variable stays stuck"

    -- structure
    let bodies = [LiteralAlt (LitInt 0) (Bound 0), DefaultAlt (Bound 1), ReflAlt (Bound 2)]
    assert (shift 1 0 (Case (Bound 5) typeSort bodies) == Case (Bound 6) typeSort [LiteralAlt (LitInt 0) (Bound 1), DefaultAlt (Bound 2), ReflAlt (Bound 3)]) "shifting reaches every alternative body at the current cutoff"
    assert
        ( substituteTop (lit 9) (Case (Bound 0) typeSort [LiteralAlt (LitInt 0) (Bound 0), DefaultAlt (Bound 1), ReflAlt (Bound 0)])
            == Case (lit 9) typeSort [LiteralAlt (LitInt 0) (lit 9), DefaultAlt (Bound 0), ReflAlt (lit 9)]
        )
        "substitution reaches every alternative body"
