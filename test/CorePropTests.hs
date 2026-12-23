{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-22
-- modified: 2026-12-22
module CorePropTests (testCoreProp) where

import AST (Identifier (..), Visibility (..))
import Core.Check (check, infer, weakHeadNormalize)
import Core.Error (CoreError (..))
import Core.Syntax (CaseAlt (..), DataDecl (..), GlobalEnv (..), GlobalRef (..), Term (..), emptyGlobalEnv)
import Core.Validate (validateGlobalEnv)
import Data.Either (isLeft)
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text
import Support (assert)

-- | exercise explicit proposition sorts, impredicative products, and core elimination safety.
testCoreProp :: IO ()
testCoreProp = do
    let emptyEnv = envWith "Empty" emptyDecl
        emptyCase = Case (Bound 0) (Lambda Explicit (dataRef "Empty") (dataRef "Nat")) []
        oneCase =
            Case
                (apply (constructor "One" "MkOne") (constructor "Proof" "MkProof"))
                (Lambda Explicit (dataRef "One") (dataRef "Nat"))
                [ConstructorAlt (constructorRef "One" "MkOne") 1 (constructor "Nat" "Zero")]
        indexedCase =
            Case
                (apply (constructor "Indexed" "MkIndexed") (constructor "Nat" "Zero"))
                ( Lambda Explicit (dataRef "Nat")
                    (Lambda Explicit (apply (dataRef "Indexed") (Bound 0)) (dataRef "Nat"))
                )
                [ConstructorAlt (constructorRef "Indexed" "MkIndexed") 1 (constructor "Nat" "Zero")]
        boxValue = apply (apply (constructor "Box" "MkBox") (dataRef "Nat")) (constructor "Nat" "Zero")
        boxCase = Case boxValue (Lambda Explicit (dataRef "Box") (dataRef "Nat")) [ConstructorAlt (constructorRef "Box" "MkBox") 2 (constructor "Nat" "Zero")]
        twoLargeCase = twoCase (Lambda Explicit (dataRef "Two") (dataRef "Nat"))
        sortCase = twoCase (Lambda Explicit (dataRef "Two") Prop)
        letCase =
            twoCase
                ( Let
                    (Pi Explicit (dataRef "Two") typeSort)
                    (Lambda Explicit (dataRef "Two") (dataRef "Nat"))
                    (Bound 0)
                )
        functionCase =
            Case
                boxValue
                (Lambda Explicit (dataRef "Box") (Pi Explicit (dataRef "Nat") (dataRef "Nat")))
                [ConstructorAlt (constructorRef "Box" "MkBox") 2 (constructor "Nat" "Zero")]
        hiddenCase = twoCase (Global (DefinitionRef hiddenMotive))
        mutualCase = Case (Bound 0) (Lambda Explicit (dataRef "LeftProp") (dataRef "Nat")) [ConstructorAlt (constructorRef "LeftProp" "MkLeft") 1 (constructor "Nat" "Zero")]
        impredicative = Pi Explicit Prop (Pi Explicit (Bound 0) (Bound 1))
    assert (infer emptyGlobalEnv [] Prop == Right typeSort) "Prop itself inhabits Type"
    assert (infer emptyGlobalEnv [] impredicative == Right Prop) "products ending in a proposition are impredicative"
    assert (validateGlobalEnv (envWith "Record" recordDecl) == Right ()) "a Type record may contain a proof field"
    assert (validateGlobalEnv (envWith "PropRecord" propositionRecordDecl) == Right ()) "a Type record may contain a proposition field"
    assert (validateGlobalEnv (envWith "Box" boxDecl) == Right ()) "a Prop datatype has no constructor field universe bound"
    assert (validateGlobalEnv mutualEnv == Right ()) "nested global references can form a valid mutual Prop block"
    assert ((infer emptyEnv [dataRef "Empty"] emptyCase >>= weakHeadNormalize emptyEnv) == Right (dataRef "Nat")) "an empty Prop permits elimination into Type"
    assert (hasType (envWith "One" oneProofDecl) oneCase == Right (dataRef "Nat")) "a single-constructor Prop with proof fields permits large elimination"
    assert (hasType (envWith "Indexed" indexedDecl) indexedCase == Right (dataRef "Nat")) "a field used as a result index permits large elimination"
    assert (hasPropError (envWith "Two" twoDecl) [] twoLargeCase (ident "Two")) "a two-constructor Prop cannot eliminate into Type"
    assert (hasPropError (envWith "Box" boxDecl) [] boxCase (ident "Box")) "a Prop constructor with hidden Type data cannot eliminate into Type"
    assert (hasPropError mutualEnv [dataRef "LeftProp"] mutualCase (ident "LeftProp")) "mutual Prop datatypes cannot eliminate into Type"
    assert (hasPropError hiddenEnv [] hiddenCase (ident "Two")) "a motive hidden behind definitions cannot evade the elimination guard"
    assert (hasPropError (envWith "Two" twoDecl) [] letCase (ident "Two")) "a motive hidden behind a let cannot evade the elimination guard"
    assert (hasPropError (envWith "Two" twoDecl) [] sortCase (ident "Two")) "a motive returning Prop itself still eliminates into Type"
    assert (isLeft (check baseEnv [] (dataRef "Proof") typeSort)) "a proposition cannot be used cumulatively as a Type"
    assert (isLeft (check emptyGlobalEnv [] typeSort Prop)) "a Type universe cannot be used as a proposition"
    assert (isLeft (validateGlobalEnv highFieldEnv)) "a Type universe still rejects a field above its level"
    assert (isLeft (validateGlobalEnv nonPositiveEnv)) "non-positive Prop data is rejected"
    assert (hasPropError (envWith "Box" boxDecl) [] functionCase (ident "Box")) "function-valued Type motives remain large eliminations"

-- | build an identifier from a fixture label.
ident :: String -> Identifier
ident = Identifier . Text.pack

-- | refer to a datatype by its fixture label.
dataRef :: String -> Term
dataRef name = Global (DataRef (ident name))

-- | refer to a constructor under its owning datatype.
constructorRef :: String -> String -> GlobalRef
constructorRef owner name = ConstructorRef (ident owner) (ident name)

-- | construct a global constructor term.
constructor :: String -> String -> Term
constructor owner name = Global (constructorRef owner name)

-- | apply terms with explicit visibility.
apply :: Term -> Term -> Term
apply = Application Explicit

-- | identify the lowest numeric type universe.
typeSort :: Term
typeSort = Sort (-1)

natDecl :: DataDecl
natDecl = DataDecl typeSort 0 (Map.singleton (ident "Zero") (dataRef "Nat"))

proofDecl :: DataDecl
proofDecl = DataDecl Prop 0 (Map.singleton (ident "MkProof") (dataRef "Proof"))

emptyDecl :: DataDecl
emptyDecl = DataDecl Prop 0 Map.empty

twoDecl :: DataDecl
twoDecl = DataDecl Prop 0 (Map.fromList [(ident "First", dataRef "Two"), (ident "Second", dataRef "Two")])

oneProofDecl :: DataDecl
oneProofDecl = DataDecl Prop 0 (Map.singleton (ident "MkOne") (Pi Explicit (dataRef "Proof") (dataRef "One")))

indexedDecl :: DataDecl
indexedDecl = DataDecl (Pi Explicit (dataRef "Nat") Prop) 0 (Map.singleton (ident "MkIndexed") (Pi Explicit (dataRef "Nat") (apply (dataRef "Indexed") (Bound 0))))

boxDecl :: DataDecl
boxDecl = DataDecl Prop 0 (Map.singleton (ident "MkBox") (Pi Explicit typeSort (Pi Explicit (Bound 0) (dataRef "Box"))))

recordDecl :: DataDecl
recordDecl = DataDecl typeSort 0 (Map.singleton (ident "MkRecord") (Pi Explicit (dataRef "Proof") (dataRef "Record")))

propositionRecordDecl :: DataDecl
propositionRecordDecl = DataDecl typeSort 0 (Map.singleton (ident "MkPropRecord") (Pi Explicit Prop (dataRef "PropRecord")))

baseEnv :: GlobalEnv
baseEnv = emptyGlobalEnv{globalDataDeclarations = Map.fromList [(ident "Nat", natDecl), (ident "Proof", proofDecl)]}

-- | extend the shared fixture environment with one datatype.
envWith :: String -> DataDecl -> GlobalEnv
envWith name declaration = baseEnv{globalDataDeclarations = Map.insert (ident name) declaration (globalDataDeclarations baseEnv)}

-- | build a two-constructor case with the supplied motive.
twoCase :: Term -> Term
twoCase motive =
    Case
        (constructor "Two" "First")
        motive
        [ ConstructorAlt (constructorRef "Two" "First") 0 (constructor "Nat" "Zero")
        , ConstructorAlt (constructorRef "Two" "Second") 0 (constructor "Nat" "Zero")
        ]

mutualBridge :: Identifier
mutualBridge = ident "mutualBridge"

mutualEnv :: GlobalEnv
mutualEnv =
    emptyGlobalEnv
        { globalTypes = Map.singleton mutualBridge Prop
        , globalDefinitions = Map.singleton mutualBridge (Pi Explicit (dataRef "Nat") (dataRef "RightProp"))
        , globalDataDeclarations =
            Map.fromList
                [ (ident "LeftProp", DataDecl Prop 0 (Map.singleton (ident "MkLeft") (Pi Explicit (Global (DefinitionRef mutualBridge)) (dataRef "LeftProp"))))
                , (ident "RightProp", DataDecl Prop 0 (Map.singleton (ident "MkRight") (Pi Explicit (Pi Explicit (dataRef "Nat") (dataRef "LeftProp")) (dataRef "RightProp"))))
                , (ident "Nat", natDecl)
                ]
        }

hiddenResult :: Identifier
hiddenResult = ident "hiddenResult"

hiddenMotive :: Identifier
hiddenMotive = ident "hiddenMotive"

hiddenEnv :: GlobalEnv
hiddenEnv =
    (envWith "Two" twoDecl)
        { globalTypes =
            Map.fromList
                [ (hiddenResult, Sort 0)
                , (hiddenMotive, Pi Explicit (dataRef "Two") (Global (DefinitionRef hiddenResult)))
                ]
        , globalDefinitions =
            Map.fromList
                [ (hiddenResult, typeSort)
                , (hiddenMotive, Lambda Explicit (dataRef "Two") (dataRef "Nat"))
                ]
        }

highFieldEnv :: GlobalEnv
highFieldEnv =
    envWith
        "HighField"
        (DataDecl (Sort 0) 0 (Map.singleton (ident "MkHighField") (Pi Explicit (Sort 0) (dataRef "HighField"))))

nonPositiveEnv :: GlobalEnv
nonPositiveEnv =
    emptyGlobalEnv
        { globalDataDeclarations =
            Map.fromList
                [ (ident "BadProp", DataDecl Prop 0 (Map.singleton (ident "MkBad") (Pi Explicit (Pi Explicit (dataRef "BadProp") (dataRef "Nat")) (dataRef "BadProp"))))
                , (ident "Nat", natDecl)
                ]
        }

-- | infer and normalize a case result for stable fixture comparisons.
hasType :: GlobalEnv -> Term -> Either CoreError Term
hasType env term = infer env [] term >>= weakHeadNormalize env

-- | recognize the dedicated error for the expected datatype.
hasPropError :: GlobalEnv -> [Term] -> Term -> Identifier -> Bool
hasPropError env locals term expectedName =
    case infer env locals term of
        Left (PropEliminationForbidden actualName) -> actualName == expectedName
        _ -> False
