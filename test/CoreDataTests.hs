{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-08
-- modified: 2026-12-26
module CoreDataTests (testCoreData) where

import AST (Identifier (..), Literal (..), PrimType (..), Visibility (..))
import Core.Check (CoreError (..), convertible, infer)
import Core.Level (Level (..))
import Core.Syntax (CaseAlt (..), DataDecl (..), GlobalEnv (..), GlobalRef (..), Term (..), emptyGlobalEnv, globalTypeOf, typeAt, typeSort)
import Core.Validate (GlobalNamespace (..), ValidationError (..), validateClosedGlobalEnv, validateGlobalEnv)
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text
import Support (assert)

-- | create an identifier from source text for core test fixtures.
ident :: String -> Identifier
ident = Identifier . Text.pack


-- | denote the integer primitive type in core fixtures.
int :: Term
int = PrimitiveType PTInt

-- | refer to a datatype by its unqualified test name.
dataType :: String -> Term
dataType = Global . DataRef . ident

-- | refer to a constructor together with its owning datatype.
constructor :: String -> String -> Term
constructor owner name = Global (ConstructorRef (ident owner) (ident name))

-- | apply a term with explicit visibility.
apply :: Term -> Term -> Term
apply = Application Explicit

-- | construct a datatype declaration from its closed type and constructors.
declaration :: Term -> Int -> [(String, Term)] -> DataDecl
declaration ty parameters constructors = DataDecl ty parameters (Map.fromList [(ident name, constructorType) | (name, constructorType) <- constructors])

-- | build an environment containing only the supplied data declarations.
environment :: [(String, DataDecl)] -> GlobalEnv
environment declarations = emptyGlobalEnv{globalDataDeclarations = Map.fromList [(ident name, decl) | (name, decl) <- declarations]}

-- | provide canonical nat, list, and vector declarations for shared fixtures.
nat, list, vec :: DataDecl
nat = declaration typeSort 0 [("Zero", dataType "Nat"), ("Succ", Pi Explicit (dataType "Nat") (dataType "Nat"))]
list =
    declaration
        (Pi Explicit typeSort typeSort)
        1
        [ ("Nil", Pi Explicit typeSort (apply (dataType "List") (Bound 0)))
        , ("Cons", Pi Explicit typeSort (Pi Explicit (Bound 0) (Pi Explicit (apply (dataType "List") (Bound 1)) (apply (dataType "List") (Bound 2)))))
        ]
vec =
    declaration
        (Pi Explicit typeSort (Pi Explicit (dataType "Nat") typeSort))
        1
        [ ("VNil", Pi Explicit typeSort (apply (apply (dataType "Vec") (Bound 0)) (constructor "Nat" "Zero")))
        ,
            ( "VCons"
            , Pi
                Explicit
                typeSort
                ( Pi
                    Explicit
                    (dataType "Nat")
                    ( Pi
                        Explicit
                        (Bound 1)
                        ( Pi
                            Explicit
                            (apply (apply (dataType "Vec") (Bound 2)) (Bound 1))
                            (apply (apply (dataType "Vec") (Bound 3)) (apply (constructor "Nat" "Succ") (Bound 2)))
                        )
                    )
                )
            )
        ]

-- | collect shared declarations used by positive and negative tests.
base :: [(String, DataDecl)]
base = [("Nat", nat), ("List", list), ("Vec", vec)]

-- | validate the provided declarations in a fresh test environment.
validated :: [(String, DataDecl)] -> Either ValidationError ()
validated = validateGlobalEnv . environment

-- | exercise core data validation, positivity, termination ordering, and namespace checks.
testCoreData :: IO ()
testCoreData = do
    assert (validated base == Right ()) "Nat, List and an indexed Vec validate"
    assert (validated base == validated base) "validation is deterministic"
    let env = environment base
    assert (globalTypeOf env (ConstructorRef (ident "Nat") (ident "Succ")) == Just (Pi Explicit (dataType "Nat") (dataType "Nat"))) "constructors have global types"
    assert (globalTypeOf env (DataRef (ident "List")) == Just (Pi Explicit typeSort typeSort) && globalTypeOf env (DataRef (ident "Missing")) == Nothing) "data types have global types"
    assert (infer env [] (apply (constructor "Nat" "Succ") (constructor "Nat" "Zero")) == Right (dataType "Nat")) "constructors infer through the data environment"

    -- telescopes
    let withNat extra = ("Nat", nat) : extra
        brokenDeclarations name ty parameters constructors = validated (withNat [(name, declaration ty parameters constructors)])
    assert (brokenDeclarations "D" typeSort 0 [("C", dataType "Nat")] == Left (ConstructorResultMismatch (ident "D") (ident "C") (dataType "Nat"))) "a constructor must build its own datatype"
    assert (validated [("Nat", nat{coreDataParameterCount = 1})] == Left (InvalidDataParameterCount (ident "Nat") 1 0)) "too many parameters are rejected"
    assert (validated [("Nat", nat{coreDataParameterCount = -1})] == Left (InvalidDataParameterCount (ident "Nat") (-1) 0)) "negative parameters are rejected"
    assert
        ( brokenDeclarations "D" (Pi Explicit typeSort typeSort) 1 [("C", apply (dataType "D") int)]
            == Left (ConstructorTelescopeTooShort (ident "D") (ident "C") 0 1)
        )
        "a constructor with fewer binders than parameters is rejected"
    assert
        ( brokenDeclarations "D" (Pi Explicit typeSort typeSort) 1 [("C", Pi Explicit typeSort (apply (dataType "D") int))]
            == Left (NonUniformDataParameter (ident "D") (ident "C") 0 (Bound 0) int)
        )
        "a constructor may not fix a parameter"
    let alias = ident "Alias"
        withAlias declarations = (environment declarations){globalTypes = Map.singleton alias (typeAt 1), globalDefinitions = Map.singleton alias (Pi Explicit typeSort typeSort)}
        aliased constructorType = withAlias [("D", declaration (Global (DefinitionRef alias)) 1 [("C", constructorType)])]
    assert (validateGlobalEnv (aliased (Pi Explicit typeSort (apply (dataType "D") (Bound 0)))) == Right ()) "a datatype type behind a definition has its normalized arity"
    assert
        ( case validateGlobalEnv (aliased (dataType "D")) of
            Left (InvalidConstructorType (Identifier "D") (Identifier "C") (ExpectedSort _)) -> True
            _ -> False
        )
        "a constructor returning an unapplied datatype is not a type"
    let constructorAlias = ident "CAlias"
        hidden = Pi Explicit typeSort (apply (dataType "D") (Bound 0))
        hiddenTelescope definitions constructorType =
            (environment [("D", declaration (Pi Explicit typeSort typeSort) 1 [("C", constructorType)])]){globalTypes = Map.singleton constructorAlias (typeAt 1), globalDefinitions = definitions}
    assert (validateGlobalEnv (hiddenTelescope (Map.singleton constructorAlias hidden) (Global (DefinitionRef constructorAlias))) == Right ()) "constructor binders are normalized through definitions"
    assert (validateGlobalEnv (hiddenTelescope Map.empty (Let (typeAt 1) hidden (Bound 0))) == Right ()) "constructor binders are normalized through a let"
    let fieldAlias = ident "FieldAlias"
        negativeThroughAlias =
            (environment [("Bad", declaration typeSort 0 [("MkBad", Global (DefinitionRef fieldAlias))])])
                { globalTypes = Map.singleton fieldAlias typeSort
                , globalDefinitions = Map.singleton fieldAlias (Pi Explicit (Pi Explicit (dataType "Bad") int) (dataType "Bad"))
                }
    assert (validateGlobalEnv negativeThroughAlias == Left (NonStrictlyPositive (ident "Bad") (ident "MkBad") (ident "Bad"))) "positivity sees fields hidden behind a definition"
    assert
        ( case brokenDeclarations "D" (Pi Implicit typeSort typeSort) 0 [("C", Pi Explicit typeSort (apply (apply (dataType "D") (Bound 0)) (Bound 0)))] of
            Left (InvalidConstructorType _ _ (VisibilityMismatch Implicit Explicit)) -> True
            _ -> False
        )
        "a visibility mismatch is caught by the checker before the shape check"
    assert (case validated [("D", declaration (Literal (LitInt 1)) 0 [])] of Left (InvalidDataType _ (ExpectedSort _)) -> True; _ -> False) "a datatype must be a type"
    assert (case brokenDeclarations "D" typeSort 0 [("C", Literal (LitInt 1))] of Left (InvalidConstructorType _ _ (ExpectedSort _)) -> True; _ -> False) "a constructor type must be a type"

    -- namespaces
    let nameEnvironment extras = (environment base){globalTypes = Map.fromList [(ident name, ty) | (name, ty) <- extras]}
    assert (validateGlobalEnv (nameEnvironment [("Nat", typeSort)]) == Left (DuplicateGlobalName (ident "Nat") [OrdinaryType, DataType])) "an ordinary type may not reuse a datatype name"
    assert (validateGlobalEnv (nameEnvironment [("Zero", dataType "Nat")]) == Left (DuplicateGlobalName (ident "Zero") [OrdinaryType, DataConstructor])) "an ordinary type may not reuse a constructor name"
    assert
        ( validated [("A", declaration typeSort 0 [("C", dataType "A")]), ("B", declaration typeSort 0 [("C", dataType "B")])]
            == Left (ConstructorInMultipleData (ident "C") [ident "A", ident "B"])
        )
        "a constructor has one owner"
    assert (validateGlobalEnv (environment base){globalDefinitions = Map.singleton (ident "Nat") typeSort} == Left (DefinitionOfDataConstant (ident "Nat"))) "a datatype cannot be defined"
    assert (validateGlobalEnv (environment base){globalDefinitions = Map.singleton (ident "Zero") (constructor "Nat" "Zero")} == Left (DefinitionOfDataConstant (ident "Zero"))) "a constructor cannot be defined"
    assert (validateGlobalEnv (environment base){globalDefinitions = Map.singleton (ident "f") (constructor "Nat" "Zero")} == Left (DefinitionWithoutType (ident "f"))) "a definition needs an ordinary type"

    -- positivity
    let bad = declaration typeSort 0 [("MkBad", Pi Explicit (Pi Explicit (dataType "Bad") int) (dataType "Bad"))]
        tree = declaration typeSort 0 [("Leaf", dataType "Tree"), ("Node", Pi Explicit (dataType "Tree") (Pi Explicit (dataType "Tree") (dataType "Tree"))), ("Wide", Pi Explicit (Pi Explicit (dataType "Nat") (dataType "Tree")) (dataType "Tree"))]
    assert (validated [("Bad", bad)] == Left (NonStrictlyPositive (ident "Bad") (ident "MkBad") (ident "Bad"))) "a negative occurrence is rejected"
    assert
        ( validated [("Bad", declaration typeSort 0 [("MkBad", Pi Explicit (Pi Explicit (Pi Explicit (dataType "Bad") int) int) (dataType "Bad"))])]
            == Left (NonStrictlyPositive (ident "Bad") (ident "MkBad") (ident "Bad"))
        )
        "a doubly nested occurrence to the left of an arrow is rejected"
    assert (validated (("Tree", tree) : base) == Right ()) "direct and function-result recursion are accepted"
    let mutualBad =
            [ ("A", declaration typeSort 0 [("MkA", Pi Explicit (Pi Explicit (dataType "B") int) (dataType "A"))])
            , ("B", declaration typeSort 0 [("MkB", Pi Explicit (dataType "A") (dataType "B"))])
            ]
        mutualGood =
            [ ("A", declaration typeSort 0 [("A0", dataType "A"), ("MkA", Pi Explicit (dataType "B") (dataType "A"))])
            , ("B", declaration typeSort 0 [("MkB", Pi Explicit (dataType "A") (dataType "B"))])
            ]
    assert (validated mutualBad == Left (NonStrictlyPositive (ident "A") (ident "MkA") (ident "B"))) "mutual negative recursion is rejected"
    assert (validated mutualGood == Right ()) "mutual positive recursion is accepted"
    let rose = declaration typeSort 0 [("RoseNode", Pi Explicit (apply (dataType "List") (dataType "Rose")) (dataType "Rose"))]
    assert (validated (("Rose", rose) : base) == Left (NonStrictlyPositive (ident "Rose") (ident "RoseNode") (ident "Rose"))) "recursion through another type constructor is conservatively rejected"
    assert (validated (("Tree", tree) : base) == validated (("Tree", tree) : base)) "positivity results are deterministic"

    let computedName = ident "computed"
        computedType = Pi Explicit (dataType "Nat") typeSort
        computedBody =
            Lambda Explicit (dataType "Nat") $
                Case
                    (Bound 0)
                    (Lambda Explicit (dataType "Nat") typeSort)
                    [ ConstructorAlt (ConstructorRef (ident "Nat") (ident "Zero")) 0 (Pi Explicit (dataType "Bad") int)
                    , ConstructorAlt
                        (ConstructorRef (ident "Nat") (ident "Succ"))
                        1
                        (apply (Global (DefinitionRef computedName)) (Bound 0))
                    ]
        computedField = apply (Global (DefinitionRef computedName)) (apply (constructor "Nat" "Succ") (constructor "Nat" "Zero"))
        computedBadEnv =
            (environment (("Bad", declaration typeSort 0 [("MkBad", Pi Explicit (Pi Explicit computedField int) (dataType "Bad"))]) : base))
                { globalTypes = Map.singleton computedName computedType
                , globalDefinitions = Map.singleton computedName computedBody
                }
        positiveName = ident "positiveComputed"
        positiveBody =
            Lambda Explicit (dataType "Nat") $
                Case
                    (Bound 0)
                    (Lambda Explicit (dataType "Nat") typeSort)
                    [ ConstructorAlt (ConstructorRef (ident "Nat") (ident "Zero")) 0 int
                    , ConstructorAlt
                        (ConstructorRef (ident "Nat") (ident "Succ"))
                        1
                        (apply (Global (DefinitionRef positiveName)) (Bound 0))
                    ]
        positiveField = apply (Global (DefinitionRef positiveName)) (apply (constructor "Nat" "Succ") (constructor "Nat" "Zero"))
        positiveComputedEnv =
            (environment (("Good", declaration typeSort 0 [("MkGood", Pi Explicit (Pi Explicit positiveField int) (dataType "Good"))]) : base))
                { globalTypes = Map.singleton positiveName computedType
                , globalDefinitions = Map.singleton positiveName positiveBody
                }
    assert
        (validateGlobalEnv computedBadEnv == Left (NonStrictlyPositive (ident "Bad") (ident "MkBad") (ident "Bad")))
        ("a negative occurrence behind a terminating recursive computation is rejected: " ++ show (validateGlobalEnv computedBadEnv))
    assert (validateGlobalEnv positiveComputedEnv == Right ()) "a terminating positive computation is accepted"

    -- qualified references: a datatype and its constructor may share a spelling
    let unit = declaration typeSort 0 [("Unit", dataType "Unit")]
        pair =
            declaration
                (Pi Explicit typeSort (Pi Explicit typeSort typeSort))
                2
                [("Pair", Pi Explicit typeSort (Pi Explicit typeSort (Pi Explicit (Bound 1) (Pi Explicit (Bound 1) (apply (apply (dataType "Pair") (Bound 3)) (Bound 2))))))]
        sameSpelling = [("Unit", unit), ("Pair", pair)]
        sameEnvironment = environment sameSpelling
    assert (validated sameSpelling == Right ()) "a datatype and its constructor may share a spelling"
    assert (infer sameEnvironment [] (dataType "Unit") == Right typeSort) "the datatype reference has the datatype's type"
    assert (infer sameEnvironment [] (constructor "Unit" "Unit") == Right (dataType "Unit")) "the constructor reference has the constructor's type"
    assert (infer sameEnvironment [] (constructor "Pair" "Pair") == Right (Pi Explicit typeSort (Pi Explicit typeSort (Pi Explicit (Bound 1) (Pi Explicit (Bound 1) (apply (apply (dataType "Pair") (Bound 3)) (Bound 2))))))) "a parameterized same-spelled constructor infers"
    assert (infer sameEnvironment [] (constructor "Nat" "Unit") == Left (UnboundGlobal (ConstructorRef (ident "Nat") (ident "Unit")))) "a constructor does not resolve under another owner"
    assert (infer sameEnvironment [] (Global (DefinitionRef (ident "Unit"))) == Left (UnboundGlobal (DefinitionRef (ident "Unit")))) "a definition reference does not reach datatypes"
    assert
        ( validateGlobalEnv (nameEnvironment [("Unit", typeSort)]){globalDataDeclarations = Map.fromList [(ident "Unit", unit)]}
            == Left (DuplicateGlobalName (ident "Unit") [OrdinaryType, DataType, DataConstructor])
        )
        "an ordinary global may not share a datatype and constructor spelling"

    -- universe, parameter domain, termination, closed environments, and partial witnesses
    assert
        (validated [("BadKind", declaration (Pi Explicit int int) 0 [])] == Left (DataResultNotSort (ident "BadKind") int))
        "a datatype result must be a sort"
    assert
        ( validated [("Box", declaration typeSort 0 [("MkBox", Pi Explicit typeSort (Pi Explicit (Bound 0) (dataType "Box")))])]
            == Left (ConstructorFieldUniverseTooLarge (ident "Box") (ident "MkBox") (LevelNumeral 2) (LevelSucc LevelZero))
        )
        "constructor field universe cannot exceed datatype sort"
    assert
        ( validated [("D", declaration (Pi Explicit (typeAt 1) typeSort) 1 [("C", Pi Explicit typeSort (apply (dataType "D") (Bound 0)))])]
            == Left (InvalidConstructorType (ident "D") (ident "C") (TypeMismatch (typeAt 1) typeSort))
        )
        "constructor parameter domain must match datatype parameter domain, and a smaller universe does not fit"

    let badVoid =
            emptyGlobalEnv
                { globalTypes = Map.singleton (ident "bad") Void
                , globalDefinitions = Map.singleton (ident "bad") (Global (DefinitionRef (ident "bad")))
                }
    assert (validateGlobalEnv badVoid == Left (NonTerminatingCoreDefinition (ident "bad"))) "direct non-termination is rejected"

    let natToNat = Pi Explicit (dataType "Nat") (dataType "Nat")
        mutualNonTerm =
            (environment base)
                { globalTypes = Map.fromList [(ident "f", natToNat), (ident "g", natToNat)]
                , globalDefinitions =
                    Map.fromList
                        [ (ident "f", Lambda Explicit (dataType "Nat") (apply (Global (DefinitionRef (ident "g"))) (Bound 0)))
                        , (ident "g", Lambda Explicit (dataType "Nat") (apply (Global (DefinitionRef (ident "f"))) (Bound 0)))
                        ]
                }
    assert (validateGlobalEnv mutualNonTerm == Left (NonTerminatingCoreDefinition (ident "f"))) "mutual non-termination is rejected"

    let addType = Pi Explicit (dataType "Nat") (Pi Explicit (dataType "Nat") (dataType "Nat"))
        addDef =
            Lambda Explicit (dataType "Nat")
                $ Lambda Explicit (dataType "Nat")
                $ Case
                    (Bound 1)
                    (Lambda Explicit (dataType "Nat") (dataType "Nat"))
                    [ ConstructorAlt (ConstructorRef (ident "Nat") (ident "Zero")) 0 (Bound 0)
                    , ConstructorAlt
                        (ConstructorRef (ident "Nat") (ident "Succ"))
                        1
                        (apply (constructor "Nat" "Succ") (apply (apply (Global (DefinitionRef (ident "add"))) (Bound 0)) (Bound 1)))
                    ]
        addEnv =
            (environment base)
                { globalTypes = Map.singleton (ident "add") addType
                , globalDefinitions = Map.singleton (ident "add") addDef
                }
    assert (validateGlobalEnv addEnv == Right ()) "structurally recursive add validates in open env"
    assert (validateClosedGlobalEnv addEnv == Right ()) "structurally recursive add validates in closed env"

    let axiomEnv = (environment base){globalTypes = Map.singleton (ident "ax") (dataType "Nat")}
    assert (validateGlobalEnv axiomEnv == Right ()) "axiom is accepted in open env"
    assert (validateClosedGlobalEnv axiomEnv == Left (UnjustifiedGlobalAxiom (ident "ax"))) "axiom is rejected in closed env"

    let partialEnv =
            (environment base)
                { globalTypes = Map.singleton (ident "p") (dataType "Nat")
                , globalPartialWitnesses = Map.singleton (ident "p") (constructor "Nat" "Zero")
                }
    assert (validateClosedGlobalEnv partialEnv == Right ()) "partial definition with total witness validates in closed env"
    assert (convertible partialEnv (Global (DefinitionRef (ident "p"))) (constructor "Nat" "Zero") == Right False) "partial definition stays opaque during conversion"

    let cyclicPartialEnv =
            (environment base)
                { globalTypes = Map.singleton (ident "p") (dataType "Nat")
                , globalPartialWitnesses = Map.singleton (ident "p") (Global (DefinitionRef (ident "p")))
                }
    assert (validateGlobalEnv cyclicPartialEnv == Left (CyclicPartialWitness (ident "p"))) "self-witnessed partial definition is rejected"

    let partialAndDefinedEnv =
            (environment base)
                { globalTypes = Map.singleton (ident "p") (dataType "Nat")
                , globalDefinitions = Map.singleton (ident "p") (constructor "Nat" "Zero")
                , globalPartialWitnesses = Map.singleton (ident "p") (constructor "Nat" "Zero")
                }
    assert (validateGlobalEnv partialAndDefinedEnv == Left (PartialAlsoDefined (ident "p"))) "definition cannot be both total and partial"

    let unitDecl = declaration typeSort 0 [("Unit", dataType "Unit")]
        pairDecl =
            declaration
                (Pi Explicit typeSort (Pi Explicit typeSort typeSort))
                2
                [("Pair", Pi Explicit typeSort (Pi Explicit typeSort (Pi Explicit (Bound 1) (Pi Explicit (Bound 1) (apply (apply (dataType "Pair") (Bound 3)) (Bound 2))))))]
        tupleNName = ident "TupleN"
        tupleNType = Pi Explicit (dataType "Nat") typeSort
        tupleNBody =
            Lambda Explicit (dataType "Nat") $
                Case
                    (Bound 0)
                    (Lambda Explicit (dataType "Nat") typeSort)
                    [ ConstructorAlt (ConstructorRef (ident "Nat") (ident "Zero")) 0 (dataType "Unit")
                    , ConstructorAlt
                        (ConstructorRef (ident "Nat") (ident "Succ"))
                        1
                        (apply (apply (dataType "Pair") int) (apply (Global (DefinitionRef tupleNName)) (Bound 0)))
                    ]
        tupleVecDecl =
            declaration
                (Pi Explicit (dataType "Nat") typeSort)
                0
                [("MkTV", Pi Explicit (dataType "Nat") (Pi Explicit (apply (Global (DefinitionRef tupleNName)) (Bound 0)) (apply (dataType "TupleVec") (Bound 1))))]
        tupleNEnv =
            (environment (("Unit", unitDecl) : ("Pair", pairDecl) : ("TupleVec", tupleVecDecl) : base))
                { globalTypes = Map.singleton tupleNName tupleNType
                , globalDefinitions = Map.singleton tupleNName tupleNBody
                }
    assert (validateGlobalEnv tupleNEnv == Right ()) "recursive type-level TupleN terminates in positivity check"

    let badFnName = ident "badFn"
        badFnType = Pi Explicit typeSort typeSort
        badFnBody = Lambda Explicit typeSort (apply (Global (DefinitionRef badFnName)) (Bound 0))
        badUseDecl = declaration typeSort 0 [("MkBadUse", Pi Explicit (Pi Explicit (apply (Global (DefinitionRef badFnName)) int) (dataType "BadUse")) (dataType "BadUse"))]
        badUseEnv =
            (environment [("BadUse", badUseDecl)])
                { globalTypes = Map.singleton badFnName badFnType
                , globalDefinitions = Map.singleton badFnName badFnBody
                }
    assert
        (validateGlobalEnv badUseEnv == Left (NonTerminatingCoreDefinition badFnName))
        "non-terminating type-level definition in field terminates positivity check and fails termination check"
