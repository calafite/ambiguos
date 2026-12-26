{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-08
-- modified: 2026-12-25

module CoreCaseTests (testCoreCase) where

import AST (Identifier (..), Literal (..), PrimType (..), Visibility (..))
import Core.Check (CoreError (..), convertible, infer, shift, substituteTop, weakHeadNormalize)
import Core.Syntax (CaseAlt (..), DataDecl (..), GlobalEnv (..), GlobalRef (..), Term (..), emptyGlobalEnv, typeSort)
import Core.Validate (validateGlobalEnv)
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text
import Support (assert, floatLiteral)

ident :: String -> Identifier
ident = Identifier . Text.pack


int :: Term
int = PrimitiveType PTInt

dataType :: String -> Term
dataType = Global . DataRef . ident

constructor :: String -> String -> Term
constructor owner name = Global (ConstructorRef (ident owner) (ident name))

ref :: String -> String -> GlobalRef
ref owner name = ConstructorRef (ident owner) (ident name)

apply :: Term -> Term -> Term
apply = Application Explicit

nat, zero :: Term
nat = dataType "Nat"
zero = constructor "Nat" "Zero"

successor :: Term -> Term
successor = apply (constructor "Nat" "Succ")

vec :: Term -> Term -> Term
vec element index = apply (apply (dataType "Vec") element) index

identityNat :: Term -> Term -> Term
identityNat left right = apply (apply (apply Identity nat) left) right

reflNat :: Term -> Term
reflNat = apply (apply Reflexivity nat)

environment :: GlobalEnv
environment =
    emptyGlobalEnv
        { globalDataDeclarations =
            Map.fromList
                [ (ident "Nat", DataDecl typeSort 0 (Map.fromList [(ident "Zero", nat), (ident "Succ", Pi Explicit nat nat)]))
                , ( ident "Vec"
                  , DataDecl (Pi Explicit typeSort (Pi Explicit nat typeSort)) 1
                        ( Map.fromList
                            [ (ident "VNil", Pi Explicit typeSort (vec (Bound 0) zero))
                            , ( ident "VCons"
                              , Pi Explicit typeSort
                                    ( Pi Explicit nat
                                        ( Pi Explicit (Bound 1)
                                            (Pi Explicit (vec (Bound 2) (Bound 1)) (vec (Bound 3) (successor (Bound 2))))
                                        )
                                    )
                              )
                            ]
                        )
                  )
                , (ident "Tup", DataDecl typeSort 0 (Map.fromList [(ident "MkTup", Pi Explicit nat (Pi Explicit nat (dataType "Tup")))]))
                ]
        }

partialEnvironment :: GlobalEnv
partialEnvironment = environment{globalTypes = Map.fromList [(ident "partial", apply (dataType "Vec") int)]}

natAlternatives :: [CaseAlt]
natAlternatives = [ConstructorAlt (ref "Nat" "Zero") 0 (Literal (LitInt 0)), ConstructorAlt (ref "Nat" "Succ") 1 (Literal (LitInt 1))]

natMotive :: Term
natMotive = Lambda Explicit nat int

natCase :: Term -> [CaseAlt] -> Term
natCase scrutinee = Case scrutinee natMotive

testCoreCase :: IO ()
testCoreCase = do
    assert (validateGlobalEnv environment == Right ()) "the Nat, Vec and Tup environment validates"
    let infers = infer environment []
        same left right = convertible environment left right == Right True

    -- non-dependent elimination
    assert (infers (natCase zero natAlternatives) == Right (apply natMotive zero)) "a case has the motive applied to its scrutinee"
    assert (same (natCase zero natAlternatives) (Literal (LitInt 0)) && same (natCase (successor zero) natAlternatives) (Literal (LitInt 1))) "a case on a constructor reduces to its branch"
    assert (infers (natCase zero (reverse natAlternatives)) == infers (natCase zero natAlternatives)) "alternative order does not matter"
    assert (same (natCase zero (reverse natAlternatives)) (Literal (LitInt 0))) "reversed alternatives reduce the same way"

    -- alternatives
    let zeroAlt = ConstructorAlt (ref "Nat" "Zero") 0 (Literal (LitInt 0))
        succAlt = ConstructorAlt (ref "Nat" "Succ") 1 (Literal (LitInt 1))
        failure alternatives = infers (natCase zero alternatives)
    assert (failure [succAlt] == Left (MissingCaseAlternatives (ident "Nat") [ref "Nat" "Zero"])) "a missing Zero alternative is reported"
    assert (failure [zeroAlt] == Left (MissingCaseAlternatives (ident "Nat") [ref "Nat" "Succ"])) "a missing Succ alternative is reported"
    assert (failure [zeroAlt, zeroAlt, succAlt] == Left (DuplicateCaseAlternative (ref "Nat" "Zero"))) "a duplicate alternative is reported"
    assert (failure [ConstructorAlt (ref "Vec" "VNil") 0 (Literal (LitInt 0)), zeroAlt, succAlt] == Left (CaseForeignConstructor (ident "Nat") (ref "Vec" "VNil"))) "a foreign constructor is reported"
    assert (failure [ConstructorAlt (ref "Nat" "Pred") 0 (Literal (LitInt 0)), zeroAlt, succAlt] == Left (UnknownCaseConstructor (ident "Nat") (ident "Pred"))) "an unknown constructor is reported"
    assert (failure [ConstructorAlt (DefinitionRef (ident "f")) 0 (Literal (LitInt 0)), zeroAlt, succAlt] == Left (CaseAlternativeNotConstructor (DefinitionRef (ident "f")))) "a non-constructor alternative is reported"
    assert (failure [zeroAlt, ConstructorAlt (ref "Nat" "Succ") 0 (Literal (LitInt 1))] == Left (CaseBinderCount (ref "Nat" "Succ") 1 0)) "a wrong binder count is reported"
    assert (case failure [ConstructorAlt (ref "Nat" "Zero") 0 (Literal (floatLiteral 1.5)), succAlt] of Left (TypeMismatch _ _) -> True; _ -> False) "a branch of the wrong type is rejected"

    -- scrutinee
    assert (infers (natCase (Literal (LitInt 1)) natAlternatives) == Left (ExpectedDataType int)) "an Int is not a data value"
    assert (infers (natCase nat natAlternatives) == Left (ExpectedDataType typeSort)) "a datatype constant is not a data value"
    let partialFamily = apply (dataType "Vec") int
    assert (infer partialEnvironment [] (natCase (Global (DefinitionRef (ident "partial"))) natAlternatives) == Left (ExpectedDataType partialFamily)) "a partially applied family is not a data value"

    -- motives of the indexed family
    let vnilInt = apply (constructor "Vec" "VNil") int
        vecDomain index = vec int index
        idBody = identityNat (Bound 1) (Bound 1)
        goodMotive = Lambda Explicit nat (Lambda Explicit (vecDomain (Bound 0)) idBody)
        vecAlternatives =
            [ ConstructorAlt (ref "Vec" "VNil") 0 (reflNat zero)
            , ConstructorAlt (ref "Vec" "VCons") 3 (reflNat (successor (Bound 2)))
            ]
        vecCase motive alternatives = Case vnilInt motive alternatives
        expectedVecDomain = vec int (Bound 0)
    assert (infers (vecCase goodMotive vecAlternatives) == Right (apply (apply goodMotive zero) vnilInt)) "a dependent case refines the constructor index"
    assert (same (apply (apply goodMotive zero) vnilInt) (identityNat zero zero)) "the result is the identity at Zero"
    assert (same (vecCase goodMotive vecAlternatives) (reflNat zero)) "a closed dependent case reduces to its branch"
    assert
        ( case infers (vecCase goodMotive [ConstructorAlt (ref "Vec" "VNil") 0 (reflNat zero), ConstructorAlt (ref "Vec" "VCons") 3 (reflNat zero)]) of
            Left (TypeMismatch _ _) -> True
            _ -> False
        )
        "a corrupted constructor branch is rejected"
    assert
        ( infers (vecCase (Lambda Explicit (vecDomain zero) int) vecAlternatives)
            == Left (CaseMotiveDomain 0 nat (vecDomain zero))
        )
        "a motive without the index binder is rejected"
    assert
        ( infers (vecCase (Lambda Implicit nat (Lambda Explicit (vecDomain (Bound 0)) idBody)) vecAlternatives)
            == Left (CaseMotiveVisibility 0 Explicit Implicit)
        )
        "a motive index binder with the wrong visibility is rejected"
    assert
        ( infers (vecCase (Lambda Explicit nat (Lambda Explicit nat idBody)) vecAlternatives)
            == Left (CaseMotiveDomain 1 expectedVecDomain nat)
        )
        "a motive value binder with the wrong domain is rejected"
    assert
        ( infers (vecCase (Lambda Explicit nat (Lambda Explicit (vecDomain (Bound 0)) (Literal (LitInt 1)))) vecAlternatives)
            == Left (CaseMotiveResultNotType (ExpectedSort int))
        )
        "a motive that does not return a type is rejected"

    assert
        ( infers (vecCase (Lambda Explicit int (Lambda Explicit int int)) vecAlternatives)
            == Left (CaseMotiveDomain 0 nat int)
        )
        "a motive index binder of the wrong type is rejected"

    -- a stuck scrutinee
    let stuck = Case (Bound 0) natMotive natAlternatives
        openCase = Lambda Explicit nat stuck
    assert (either (const False) (\ty -> same ty (Pi Explicit nat int)) (infers openCase)) "a case on a variable has the motive's type"
    assert (weakHeadNormalize environment stuck == Right stuck) "a case on a variable stays stuck"
    assert (same stuck stuck && not (same stuck (Literal (LitInt 0))) && not (same stuck (Literal (LitInt 1)))) "a stuck case equals itself and no branch"

    -- structure
    let fieldBody = apply (apply (Bound 0) (Bound 1)) (Bound 2)
        pairCase = Case (Bound 5) typeSort [ConstructorAlt (ref "Tup" "MkTup") 2 fieldBody]
    assert (shift 1 0 pairCase == Case (Bound 6) typeSort [ConstructorAlt (ref "Tup" "MkTup") 2 (apply (apply (Bound 0) (Bound 1)) (Bound 3))]) "shifting moves free indices and leaves field binders"
    assert
        ( substituteTop (Literal (LitInt 9)) (Case (Bound 0) typeSort [ConstructorAlt (ref "Tup" "MkTup") 2 (apply (Bound 2) (Bound 3))])
            == Case (Literal (LitInt 9)) typeSort [ConstructorAlt (ref "Tup" "MkTup") 2 (apply (Literal (LitInt 9)) (Bound 2))]
        )
        "substitution reaches the outer index under the field binders"
    let tupCase body = Case (apply (apply (constructor "Tup" "MkTup") zero) (successor zero)) (Lambda Explicit (dataType "Tup") nat) [ConstructorAlt (ref "Tup" "MkTup") 2 body]
    assert (same (tupCase (Bound 1)) zero) "the first field is the first constructor argument"
    assert (same (tupCase (Bound 0)) (successor zero)) "the second field is the second constructor argument"
