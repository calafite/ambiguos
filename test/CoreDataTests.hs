{-# LANGUAGE OverloadedStrings #-}

module CoreDataTests (testCoreData) where

import AST (Identifier (..), Literal (..), PrimType (..), Visibility (..))
import Core.Check (CoreError (..), infer)
import Core.Syntax (DataDecl (..), GlobalEnv (..), Term (..), emptyGlobalEnv, globalTypeOf)
import Core.Validate (GlobalNamespace (..), ValidationError (..), validateGlobalEnv)
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text
import Support (assert)

ident :: String -> Identifier
ident = Identifier . Text.pack

typeSort :: Term
typeSort = Sort (-1)

int :: Term
int = PrimitiveType PTInt

global :: String -> Term
global = Global . ident

apply :: Term -> Term -> Term
apply = Application Explicit

declaration :: Term -> Int -> [(String, Term)] -> DataDecl
declaration ty parameters constructors = DataDecl ty parameters (Map.fromList [(ident name, constructorType) | (name, constructorType) <- constructors])

environment :: [(String, DataDecl)] -> GlobalEnv
environment declarations = emptyGlobalEnv{globalDataDeclarations = Map.fromList [(ident name, decl) | (name, decl) <- declarations]}

nat, list, vec :: DataDecl
nat = declaration typeSort 0 [("Zero", global "Nat"), ("Succ", Pi Explicit (global "Nat") (global "Nat"))]
list =
    declaration (Pi Explicit typeSort typeSort) 1
        [ ("Nil", Pi Explicit typeSort (apply (global "List") (Bound 0)))
        , ("Cons", Pi Explicit typeSort (Pi Explicit (Bound 0) (Pi Explicit (apply (global "List") (Bound 1)) (apply (global "List") (Bound 2)))))
        ]
vec =
    declaration (Pi Explicit typeSort (Pi Explicit (global "Nat") typeSort)) 1
        [ ("VNil", Pi Explicit typeSort (apply (apply (global "Vec") (Bound 0)) (global "Zero")))
        , ( "VCons"
          , Pi Explicit typeSort
                ( Pi Explicit (global "Nat")
                    ( Pi Explicit (Bound 1)
                        ( Pi Explicit (apply (apply (global "Vec") (Bound 2)) (Bound 1))
                            (apply (apply (global "Vec") (Bound 3)) (apply (global "Succ") (Bound 2)))
                        )
                    )
                )
          )
        ]

base :: [(String, DataDecl)]
base = [("Nat", nat), ("List", list), ("Vec", vec)]

validated :: [(String, DataDecl)] -> Either ValidationError ()
validated = validateGlobalEnv . environment

testCoreData :: IO ()
testCoreData = do
    assert (validated base == Right ()) "Nat, List and an indexed Vec validate"
    assert (validated base == validated base) "validation is deterministic"
    let env = environment base
    assert (globalTypeOf env (ident "Succ") == Just (Pi Explicit (global "Nat") (global "Nat"))) "constructors have global types"
    assert (globalTypeOf env (ident "List") == Just (Pi Explicit typeSort typeSort) && globalTypeOf env (ident "Missing") == Nothing) "data types have global types"
    assert (infer env [] (apply (global "Succ") (global "Zero")) == Right (global "Nat")) "constructors infer through the data environment"

    -- telescopes
    let withNat extra = ("Nat", nat) : extra
        brokenDeclarations name ty parameters constructors = validated (withNat [(name, declaration ty parameters constructors)])
    assert (brokenDeclarations "D" typeSort 0 [("C", global "Nat")] == Left (ConstructorResultMismatch (ident "D") (ident "C") (global "Nat"))) "a constructor must build its own datatype"
    assert (validated [("Nat", nat{coreDataParameterCount = 1})] == Left (InvalidDataParameterCount (ident "Nat") 1 0)) "too many parameters are rejected"
    assert (validated [("Nat", nat{coreDataParameterCount = -1})] == Left (InvalidDataParameterCount (ident "Nat") (-1) 0)) "negative parameters are rejected"
    assert
        ( brokenDeclarations "D" (Pi Explicit typeSort typeSort) 1 [("C", apply (global "D") int)]
            == Left (ConstructorTelescopeTooShort (ident "D") (ident "C") 0 1)
        )
        "a constructor with fewer binders than parameters is rejected"
    assert
        ( brokenDeclarations "D" (Pi Explicit typeSort typeSort) 1 [("C", Pi Explicit typeSort (apply (global "D") int))]
            == Left (NonUniformDataParameter (ident "D") (ident "C") 0 (Bound 0) int)
        )
        "a constructor may not fix a parameter"
    let alias = ident "Alias"
        withAlias declarations = (environment declarations){globalTypes = Map.singleton alias (Sort 0), globalDefinitions = Map.singleton alias (Pi Explicit typeSort typeSort)}
        aliased constructorType = withAlias [("D", declaration (Global alias) 1 [("C", constructorType)])]
    assert (validateGlobalEnv (aliased (Pi Explicit typeSort (apply (global "D") (Bound 0)))) == Right ()) "a datatype type behind a definition has its normalized arity"
    assert
        ( case validateGlobalEnv (aliased (global "D")) of
            Left (InvalidConstructorType (Identifier "D") (Identifier "C") (ExpectedSort _)) -> True
            _ -> False
        )
        "a constructor returning an unapplied datatype is not a type"
    let constructorAlias = ident "CAlias"
        hidden = Pi Explicit typeSort (apply (global "D") (Bound 0))
        hiddenTelescope definitions constructorType =
            (environment [("D", declaration (Pi Explicit typeSort typeSort) 1 [("C", constructorType)])]){globalTypes = Map.singleton constructorAlias (Sort 0), globalDefinitions = definitions}
    assert (validateGlobalEnv (hiddenTelescope (Map.singleton constructorAlias hidden) (Global constructorAlias)) == Right ()) "constructor binders are normalized through definitions"
    assert (validateGlobalEnv (hiddenTelescope Map.empty (Let (Sort 0) hidden (Bound 0))) == Right ()) "constructor binders are normalized through a let"
    let fieldAlias = ident "FieldAlias"
        negativeThroughAlias =
            (environment [("Bad", declaration typeSort 0 [("MkBad", Global fieldAlias)])])
                { globalTypes = Map.singleton fieldAlias (Sort 0)
                , globalDefinitions = Map.singleton fieldAlias (Pi Explicit (Pi Explicit (global "Bad") int) (global "Bad"))
                }
    assert (validateGlobalEnv negativeThroughAlias == Left (NonStrictlyPositive (ident "Bad") (ident "MkBad") (ident "Bad"))) "positivity sees fields hidden behind a definition"
    assert
        ( case brokenDeclarations "D" (Pi Implicit typeSort typeSort) 0 [("C", Pi Explicit typeSort (apply (apply (global "D") (Bound 0)) (Bound 0)))] of
            Left (InvalidConstructorType _ _ (VisibilityMismatch Implicit Explicit)) -> True
            _ -> False
        )
        "a visibility mismatch is caught by the checker before the shape check"
    assert (case validated [("D", declaration (Literal (LitInt 1)) 0 [])] of Left (InvalidDataType _ (ExpectedSort _)) -> True; _ -> False) "a datatype must be a type"
    assert (case brokenDeclarations "D" typeSort 0 [("C", Literal (LitInt 1))] of Left (InvalidConstructorType _ _ (ExpectedSort _)) -> True; _ -> False) "a constructor type must be a type"

    -- namespaces
    let nameEnvironment extras = (environment base){globalTypes = Map.fromList [(ident name, ty) | (name, ty) <- extras]}
    assert (validateGlobalEnv (nameEnvironment [("Nat", typeSort)]) == Left (DuplicateGlobalName (ident "Nat") [OrdinaryType, DataType])) "an ordinary type may not reuse a datatype name"
    assert (validateGlobalEnv (nameEnvironment [("Zero", global "Nat")]) == Left (DuplicateGlobalName (ident "Zero") [OrdinaryType, DataConstructor])) "an ordinary type may not reuse a constructor name"
    assert (validated (("Zero", declaration typeSort 0 []) : base) == Left (DuplicateGlobalName (ident "Zero") [DataType, DataConstructor])) "a datatype may not reuse a constructor name"
    assert
        ( validated [("A", declaration typeSort 0 [("C", global "A")]), ("B", declaration typeSort 0 [("C", global "B")])]
            == Left (ConstructorInMultipleData (ident "C") [ident "A", ident "B"])
        )
        "a constructor has one owner"
    assert (validateGlobalEnv (environment base){globalDefinitions = Map.singleton (ident "Nat") typeSort} == Left (DefinitionOfDataConstant (ident "Nat"))) "a datatype cannot be defined"
    assert (validateGlobalEnv (environment base){globalDefinitions = Map.singleton (ident "Zero") (global "Zero")} == Left (DefinitionOfDataConstant (ident "Zero"))) "a constructor cannot be defined"
    assert (validateGlobalEnv (environment base){globalDefinitions = Map.singleton (ident "f") (global "Zero")} == Left (DefinitionWithoutType (ident "f"))) "a definition needs an ordinary type"

    -- positivity
    let bad = declaration typeSort 0 [("MkBad", Pi Explicit (Pi Explicit (global "Bad") int) (global "Bad"))]
        tree = declaration typeSort 0 [("Leaf", global "Tree"), ("Node", Pi Explicit (global "Tree") (Pi Explicit (global "Tree") (global "Tree"))), ("Wide", Pi Explicit (Pi Explicit (global "Nat") (global "Tree")) (global "Tree"))]
    assert (validated [("Bad", bad)] == Left (NonStrictlyPositive (ident "Bad") (ident "MkBad") (ident "Bad"))) "a negative occurrence is rejected"
    assert
        ( validated [("Bad", declaration typeSort 0 [("MkBad", Pi Explicit (Pi Explicit (Pi Explicit (global "Bad") int) int) (global "Bad"))])]
            == Left (NonStrictlyPositive (ident "Bad") (ident "MkBad") (ident "Bad"))
        )
        "a doubly nested occurrence to the left of an arrow is rejected"
    assert (validated (("Tree", tree) : base) == Right ()) "direct and function-result recursion are accepted"
    let mutualBad =
            [ ("A", declaration typeSort 0 [("MkA", Pi Explicit (Pi Explicit (global "B") int) (global "A"))])
            , ("B", declaration typeSort 0 [("MkB", Pi Explicit (global "A") (global "B"))])
            ]
        mutualGood =
            [ ("A", declaration typeSort 0 [("A0", global "A"), ("MkA", Pi Explicit (global "B") (global "A"))])
            , ("B", declaration typeSort 0 [("MkB", Pi Explicit (global "A") (global "B"))])
            ]
    assert (validated mutualBad == Left (NonStrictlyPositive (ident "A") (ident "MkA") (ident "B"))) "mutual negative recursion is rejected"
    assert (validated mutualGood == Right ()) "mutual positive recursion is accepted"
    let rose = declaration typeSort 0 [("RoseNode", Pi Explicit (apply (global "List") (global "Rose")) (global "Rose"))]
    assert (validated (("Rose", rose) : base) == Left (NonStrictlyPositive (ident "Rose") (ident "RoseNode") (ident "Rose"))) "recursion through another type constructor is conservatively rejected"
    assert (validated (("Tree", tree) : base) == validated (("Tree", tree) : base)) "positivity results are deterministic"
