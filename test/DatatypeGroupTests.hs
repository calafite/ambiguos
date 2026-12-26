{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-24
-- modified: 2026-12-25

{- | the members of a mutual group of datatypes live in one sort, and a parameter that is not the same
in the whole group counts for the universe of the datatype, as an index does. the elaborator is tested
on source text and the core on environments built by hand, since each has to refuse on its own.
-}
module DatatypeGroupTests (testDatatypeGroups) where

import AST (Identifier (..), Literal (..), PrimType (..), Visibility (..))
import Core.DatatypeGroup (GroupFault (..))
import Core.Syntax (DataDecl (..), GlobalEnv (..), GlobalRef (..), Term (..), emptyGlobalEnv, typeAt, typeSort)
import Core.Validate (ValidationError (..), collectGlobalEnvErrors)
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import qualified Data.Text as Text
import ProbeSupport (assertProbes, checkText)
import Support (assert)
import TypeChecker (Context (..))
import TypeChecker.RecursiveFields (dataSizes)
import TypeChecker.UniformParameters (LimitCause (..), ParameterLimit (..), uniformPrefix)

-- | run the probes of both checkers.
testDatatypeGroups :: Context -> IO ()
testDatatypeGroups preludeContext = do
    assertProbes preludeContext acceptedProbes refusedProbes
    testOneAnswer preludeContext
    testCoreParameters
    testCorePartners
    testCoreSorts

-- | groups that are one inductive definition, and parameters that change but fit in the universe.
acceptedProbes :: [(String, Text)]
acceptedProbes =
    [ ("two datatypes with one parameter", "data Rose (a :: Type) = MkRose a (Garden a)\n\ndata Garden (a :: Type) = Bare | Plant (Rose a) (Garden a)\n\nfirst :: Rose Nat -> Nat\nfirst (MkRose x g) = x\n")
    , ("two propositions", "data West :: Prop where\n    MkWest :: East -> West\n\ndata East :: Prop where\n    MkEast :: East\n    Again :: West -> East\n")
    , ("a function field that repeats the parameter", "data Tree (a :: Type) = Leaf | Node a (Nat -> Tree a)\n")
    , ("a parameter that changes in a larger universe", "data Nest (a :: Type) :: Type 1 where\n" <> nested <> "\nheadOr :: Nat -> Nest Nat -> Nat\nheadOr d End = d\nheadOr d (More x rest) = x\n")
    , ("a small parameter that changes", "data Down (n :: Nat) :: Type where\n    Stop :: Down n\n    Step :: Down (Succ n) -> Down n\n")
    , ("a small parameter that changes after a fixed one", "data Down (a :: Type) (n :: Nat) :: Type where\n    Stop :: a -> Down a n\n    Step :: Down a (Succ n) -> Down a n\n")
    , ("a partner without a small parameter", "data West (n :: Nat) :: Type where\n    MkWest :: East -> West n\n\ndata East :: Type where\n    Done :: East\n    Again :: West Zero -> East\n")
    , ("a parameter of a proposition that changes", "data Reach (a :: Type) (r :: a -> a -> Prop) (x :: a) :: Prop where\n    MkReach :: ((y :: a) -> r y x -> Reach a r y) -> Reach a r x\n\natZero :: (r :: Nat -> Nat -> Prop) -> Reach Nat r Zero -> (y :: Nat) -> r y Zero -> Reach Nat r y\natZero r (MkReach h) = h\n")
    , ("a large parameter of a proposition that changes", "data Chain (p :: Prop) :: Prop where\n    Link :: ((q :: Prop) -> Chain (Id Prop p q)) -> Chain p\n")
    ]

-- | groups that lean refuses, each with text that the message of the elaborator must have.
refusedProbes :: [(String, Text, Text)]
refusedProbes =
    [ ("a parameter that changes in a field", "data Nest (a :: Type) :: Type where\n" <> nested, "'More' changes in a field of type 'Nest'")
    , ("a parameter that changes behind a definition", "Next :: Type -> Type\nNext a = Maybe a\n\ndata Code (a :: Type) :: Type where\n    Stop :: Code a\n    Step :: Code (Next a) -> Code a\n", "'Step' changes in a field of type 'Code'")
    , ("a parameter that changes in the result of a function", "data Code (a :: Type) :: Type where\n    Stop :: Code a\n    Step :: (Nat -> Code (Maybe a)) -> Code a\n", "'Step' changes in a field of type 'Code'")
    , ("a partner without the parameter", "data West (a :: Type) :: Type where\n    MkWest :: a -> East -> West a\n\ndata East :: Type where\n    Done :: East\n    Again :: West Nat -> East\n", "'East' does not have")
    , ("a partner with a parameter of another type", "data West (a :: Type 1) :: Type where\n    MkWest :: East Unit -> West a\n\ndata East (a :: Type) :: Type where\n    Done :: a -> East a\n    Again :: West Type -> East a\n", "'East' does not have")
    , ("a partner at another argument", "data Rose (a :: Type) :: Type where\n    MkRose :: a -> Garden Nat -> Rose a\n\ndata Garden (a :: Type) :: Type where\n    Bare :: Garden a\n    Plant :: Rose a -> Garden a -> Garden a\n", "'MkRose' changes in a field of type 'Garden'")
    , ("a proposition and data", mixed "Type" "Stop :: Body", "must live in one sort: 'Shadow' is in Prop and 'Body' is in Type")
    , ("a proposition and large data", mixed "Type 1" "Stop :: Type -> Body", "must live in one sort: 'Shadow' is in Prop and 'Body' is in Type 1")
    ]
  where
    mixed sort stop = "data Shadow :: Prop where\n    MkShadow :: Body -> Shadow\n\ndata Body :: " <> sort <> " where\n    " <> stop <> "\n    Go :: Shadow -> Body\n"

-- | the constructors of a list whose tail holds pairs.
nested :: Text
nested = "    End :: Nest a\n    More :: a -> Nest (Pair a a) -> Nest a\n"

-- | every member of a group has the same number of fixed parameters, also the ones whose own constructors repeat them all.
testOneAnswer :: Context -> IO ()
testOneAnswer preludeContext = do
    context <- checkText "a large group" preludeContext "data Rose (a :: Type) :: Type 1 where\n    MkRose :: a -> Garden Nat -> Rose a\n\ndata Garden (a :: Type) :: Type 1 where\n    Bare :: Garden a\n    Plant :: Rose a -> Garden a -> Garden a\n"
    let limitOf name = uniformPrefix (dataSizes context) context (ident name) <$> Map.lookup (ident name) (contextData context)
        changed = Just (ParameterLimit 0 (ChangedInField (ident "MkRose") (ident "Garden")))
    assert (limitOf "Rose" == changed) "a parameter that a constructor of the datatype changes is fixed"
    assert (limitOf "Garden" == changed) "a parameter that a constructor of a partner changes is fixed"
    assert (limitOf "List" == Just (ParameterLimit 1 EveryParameterFixed)) "the parameter of a list is not fixed"

-- | the core refuses a parameter that a field changes when its type is too large, wherever the field holds the datatype.
testCoreParameters :: IO ()
testCoreParameters = do
    assert (null (faults [("Nest", nest typeSort (Bound 0))])) "the core accepts a field that repeats the parameter"
    assert (faults [("Nest", nest typeSort changed)] == [tooLarge "Nest" 0]) "the core refuses a field that changes a large parameter"
    assert (null (faults [("Nest", nest (typeAt 1) changed)])) "the core accepts a parameter that changes in a larger universe"
    assert (null (faults [("Nest", nest Prop changed)])) "the core accepts a parameter that changes in a proposition"
    assert (faults [("Nest", held typeSort (function int (nestOf (function (Bound 1) (Bound 2)))))] == [tooLarge "Nest" 0]) "the core refuses a function field that changes a large parameter"
    assert (null (faults [("Nest", held typeSort (function int (nestOf (Bound 1))))])) "the core accepts a function field that repeats the parameter"
    assert (null (faults [("Two", two int (twoOf (Bound 1) (Literal (LitInt 0))))])) "the core accepts a small parameter that changes after a fixed one"
    assert (faults [("Two", two typeSort (twoOf (Bound 1) changed))] == [tooLarge "Two" 1]) "the core refuses a large parameter that changes after a fixed one, and only that one"
    assert (faults [("Two", two typeSort (twoOf (function (Bound 1) (Bound 2)) (Bound 0)))] == [tooLarge "Two" 0, tooLarge "Two" 1]) "the core counts every parameter after one that changes"
  where
    changed = function (Bound 0) (Bound 1)
    nestOf = apply (dataType "Nest")
    nest sort argument = held sort (nestOf argument)
    held sort field = DataDecl (function typeSort sort) 1 (named [("End", function typeSort (nestOf (Bound 0))), ("More", function typeSort (function field (nestOf (Bound 1))))])
    twoOf left = apply (apply (dataType "Two") left)
    two second field = DataDecl (function typeSort (function second typeSort)) 2 (named [("Only", function typeSort (function second (function field (twoOf (Bound 2) (Bound 1)))))])

-- | the core refuses a large parameter that a partner does not have, or has with another type.
testCorePartners :: IO ()
testCorePartners = do
    assert (null (faults [("West", west typeSort (east (Bound 0))), ("East", eastWith typeSort)])) "the core accepts partners with one parameter"
    assert (faults [("West", west typeSort (dataType "East")), ("East", plainEast)] == [tooLarge "West" 0]) "the core refuses a large parameter that a partner does not have"
    assert (faults [("West", west typeSort (east int)), ("East", eastWith typeSort)] == [tooLarge "East" 0, tooLarge "West" 0]) "the core refuses a partner at another argument"
    assert (faults [("West", west typeSort (east (function Prop (Bound 0)))), ("East", eastWith Prop)] == [tooLarge "West" 0]) "the core refuses a large parameter that has another type in a partner"
  where
    westOf = apply (dataType "West")
    east = apply (dataType "East")
    west parameter field = DataDecl (function parameter typeSort) 1 (named [("MkWest", function parameter (function field (westOf (Bound 1))))])
    eastWith parameter = DataDecl (function parameter typeSort) 1 (named [("Done", function parameter (east (Bound 0))), ("Again", function parameter (function (westOf (if parameter == typeSort then Bound 0 else int)) (east (Bound 1))))])
    plainEast = DataDecl typeSort 0 (named [("Done", dataType "East"), ("Again", function (westOf int) (dataType "East"))])

-- | the core refuses a group whose members live in different sorts, and only a group.
testCoreSorts :: IO ()
testCoreSorts = do
    assert (faults (group Prop typeSort) == [UnevenDatatypeGroup (GroupSortsDiffer (ident "Body") typeSort (ident "Shadow") Prop)]) "the core refuses a proposition and data that need each other"
    assert (null (faults (group Prop Prop))) "the core accepts two propositions that need each other"
    assert (null (faults (group typeSort typeSort))) "the core accepts two datatypes that need each other"
    assert (null (faults [("Shadow", holds Prop "Shadow" "Body"), ("Body", DataDecl typeSort 0 (named [("Stop", dataType "Body")]))])) "the core accepts a proposition about data that does not need it"
  where
    group shadow body = [("Shadow", holds shadow "Shadow" "Body"), ("Body", holds body "Body" "Shadow")]
    holds sort owner partner = DataDecl sort 0 (named [("Mk" ++ owner, function (dataType partner) (dataType owner))])

-- | every error of an environment that has only the given datatypes.
faults :: [(String, DataDecl)] -> [ValidationError]
faults declarations = collectGlobalEnvErrors emptyGlobalEnv{globalDataDeclarations = named declarations}

-- | the fault of a parameter that is a type, in a datatype of the lowest type universe.
tooLarge :: String -> Int -> ValidationError
tooLarge owner position = UnevenDatatypeGroup (GroupIndexTooLarge (ident owner) position (typeAt 1) typeSort)

-- | an identifier from its spelling.
ident :: String -> Identifier
ident = Identifier . Text.pack

-- | entries keyed by identifier.
named :: [(String, a)] -> Map.Map Identifier a
named entries = Map.fromList [(ident name, entry) | (name, entry) <- entries]

-- | a datatype of the environment.
dataType :: String -> Term
dataType = Global . DataRef . ident

-- | an explicit application.
apply :: Term -> Term -> Term
apply = Application Explicit

-- | an explicit product.
function :: Term -> Term -> Term
function = Pi Explicit

-- | the type of integers.
int :: Term
int = PrimitiveType PTInt
