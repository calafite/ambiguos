{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-26

{- | the datatypes that literals and primitive operations use by name.

a string literal is a list of characters, a comparison returns a truth value, and the names of these
datatypes are free in a file without the prelude. a datatype that takes such a name with other
constructors would be given a member that none of its constructors builds, so both checkers must
refuse the literal or the operation there. the elaborator is tested on source text and the core on
environments built by hand, since each has to refuse on its own.
-}
module BuiltinDataTests (testBuiltinData) where

import AST (Expression (PrimOp), Literal (..), PrimOp (..), Visibility (..))
import Core.Check (infer)
import Core.Error (CoreError (..))
import Core.Syntax (DataDecl (..), GlobalEnv (..), GlobalRef (..), Term (..), emptyGlobalEnv, typeAt)
import Data.Either (isLeft, isRight)
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import qualified Data.Text as Text
import ProbeSupport (assertProbes, assertRejected, checkText)
import StandardData (dataType, declarationOf, ident, standardData, standardDataOrder)
import Support (assert)
import TypeChecker (emptyContext, synthesize)

-- | run the probes of both checkers.
testBuiltinData :: IO ()
testBuiltinData = do
    assertProbes emptyContext acceptedProbes refusedProbes
    testElaborated
    testCoreShapes
    testCoreUses

-- | an operation that is already elaborated needs the standard datatypes as much as its name does.
testElaborated :: IO ()
testElaborated = do
    assertRejected emptyContext ("reversed built-in constructor order", "data Bool = True | False\nsame :: Bool\nsame = primIntEq 1 1\n", "The datatype 'Bool' is not the one")
    usual <- checkText "truth values" emptyContext "data Bool = False | True\n"
    other <- checkText "one truth value" emptyContext "data Bool = Yes\n"
    assert (isRight (synthesize usual (PrimOp IntEq))) "a comparison has a type over the standard truth values"
    assert (isLeft (synthesize other (PrimOp IntEq))) "a comparison has a type over other truth values"

-- | the standard datatypes, declared by the program in other ways that mean the same.
acceptedProbes :: [(String, Text)]
acceptedProbes =
    [ ("a list with another parameter name", "data List b = [] | (:) b (List b)\n\nword :: List Char\nword = \"\"\n")
    , ("every datatype of the primitives", lists <> "data Bool = False | True\n\ndata Maybe a = Nothing | Just a\n\ndata Unit = Unit\n\nfirst :: Maybe Char\nfirst = primStringIndex \"ab\" 0\n\nwrite :: IO Unit\nwrite = primIOPutStrLn (primIntToString 3)\n\nequal :: Bool\nequal = primStringEq \"a\" \"b\"\n")
    , ("other datatypes of these names without a use", "data List a = Nil | Cons a (List a)\n\ndata Bool = Yes\n\ndata Maybe a = None\n\ndata Unit = One | Two\n\nsize :: Int\nsize = 1 + 2\n")
    , ("a negation that is declared before its operator is used", "data Bool = False | True\n\nnot :: Bool -> Bool\nnot b = b\n\nvalue :: Bool\nvalue = 1 /= 2\n")
    , ("a negation that is declared after its operator is used", "data Bool = False | True\n\nvalue :: Bool\nvalue = 1 /= 2\n\nnot :: Bool -> Bool\nnot b = b\n")
    , ("an append that is declared before its operator is used", lists <> "append :: List Char -> List Char -> List Char\nappend xs ys = ys\n\njoined :: List Char\njoined = \"a\" ++ \"b\"\n")
    , ("an append that is declared after its operator is used", lists <> "joined :: List Char\njoined = \"a\" ++ \"b\"\n\nappend :: List Char -> List Char -> List Char\nappend xs ys = ys\n")
    , ("operators over the standard classes", classes <> "class Neg a where\n    negate :: a -> a\n\ninstance Neg Nat where\n    negate n = n\n\nturned :: Nat\nturned = - Zero\n\nequal :: Bool\nequal = Zero == Zero\n\nother :: Bool\nother = Zero /= Zero\n\nsum :: Nat\nsum = Zero + Zero\n\nless :: Bool\nless = Zero < Zero\n")
    ]

-- | uses of a datatype that is not the standard one, and operators whose class or function has another type.
refusedProbes :: [(String, Text, Text)]
refusedProbes =
    [ ("a list with its constructors in the other order", "data List (a :: Type) :: Type where\n    (:) :: a -> List a -> List a\n    [] :: List a\n\nword :: List Char\nword = \"ab\"\n", notStandard "List")
    , ("truth values in the other order", "data Bool = True | False\n\nsame :: Bool\nsame = primIntEq 1 1\n", notStandard "Bool")
    , ("numbers in the other order", "data Nat = Succ Nat | Zero\n\ncount :: Int\ncount = primNatToInt Zero\n", notStandard "Nat")
    , ("optional values in the other order", lists <> "data Maybe a = Just a | Nothing\n\nfirst :: Maybe Char\nfirst = primStringIndex \"ab\" 0\n", notStandard "Maybe")
    , ("a string where a list is never empty", neverEmpty <> "noList :: List Char -> Void\nnoList l = case l of { x : xs -> noList xs }\n\nboom :: Void\nboom = noList \"\"\n", notStandard "List")
    , ("a hidden field before a character", "data Nat = Zero | Succ Nat\n\ndata List (a :: Type) :: Type where\n    [] :: List a\n    (:) :: {h :: Nat} -> a -> List a -> List a\n\nsame :: Id (List Char) ((:) {Char} {Zero} 'a' []) ((:) {Char} {Succ Zero} 'a' [])\nsame = Refl (List Char) ((:) {Char} {Zero} 'a' [])\n", notStandard "List")
    , ("truth values with a parameter", "data Bool (a :: Type) = False | True\n\nsame = primIntEq 1 1\n", notStandard "Bool")
    , ("optional values over propositions", lists <> "data Maybe (a :: Prop) :: Type where\n    Nothing :: Maybe a\n    Just :: a -> Maybe a\n\nfirst = primStringIndex \"a\" 0\n", notStandard "Maybe")
    , ("numbers whose successor holds another type", "data Nat = Zero | Succ Int\n\ncount :: Int\ncount = primNatToInt Zero\n", notStandard "Nat")
    , ("a string for an empty type of lists", "data List (a :: Type) :: Type where {}\n\nword :: List Char\nword = \"a\"\n", notStandard "List")
    , ("a string made by a primitive where a list is never empty", neverEmpty <> "word :: List Char\nword = primIntToString 1\n", notStandard "List")
    , ("a string where the empty list takes a proof", "data List (a :: Type) :: Type where\n    [] :: Void -> List a\n    (:) :: a -> List a -> List a\n\nword :: List Char\nword = \"\"\n", notStandard "List")
    , ("a string where lists have one more constructor", "data List a = [] | (:) a (List a) | Other\n\nword :: List Char\nword = \"\"\n", notStandard "List")
    , ("a string where lists live in a larger universe", "data List (a :: Type) :: Type 1 where\n    [] :: List a\n    (:) :: a -> List a -> List a\n\nword = \"\"\n", notStandard "List")
    , ("a string where lists are a family", "data List :: Type -> Type 1 where\n    [] :: {a :: Type} -> List a\n    (:) :: {a :: Type} -> a -> List a -> List a\n\nword = \"\"\n", notStandard "List")
    , ("another datatype with the constructor of longer lists", "data Bag = Empty | (:) Char Bag\n", listName "Bag" ":")
    , ("another datatype with the empty list", "data Bag = [] | More Char Bag\n", listName "Bag" "[]")
    , ("a hidden field behind the empty list", "data Nat = Zero | Succ Nat\n\ndata Bag :: Type where\n    [] :: {h :: Nat} -> Bag\n    (:) :: Char -> Bag -> Bag\n\nsame :: Id Bag ('a' : ([] {Zero})) ('a' : ([] {Succ Zero}))\nsame = Refl Bag ('a' : ([] {Zero}))\n", listName "Bag" "[]")
    , ("truth values that stand for the empty type", "type Bool = Void\n\nboom :: Void\nboom = primIntEq 1 1\n", notStandard "Bool")
    , ("truth values that stand for the empty type in a local function", "data Nat = Zero | Succ Nat\n\ntype Bool = Void\n\nboom :: Nat -> Void\nboom n = helper n\n  where\n    helper :: Nat -> Void\n    helper Zero = primIntEq 1 1\n    helper (Succ k) = helper k\n", notStandard "Bool")
    , ("truth values that stand for the standard ones", "data Truth = False | True\n\ntype Bool = Truth\n\nsame :: Truth\nsame = primIntEq 1 1\n", notStandard "Bool")
    , ("lists that stand for the empty type", "type List a = Void\n\nboom :: Void\nboom = \"a\"\n", notStandard "List")
    , ("lists that are a function on types", "List :: Type -> Type\nList a = Void\n\nboom :: Void\nboom = primIntToString 1\n", notStandard "List")
    , ("optional values that stand for the empty type", lists <> "type Maybe a = Void\n\nboom :: Void\nboom = primStringIndex \"a\" 0\n", notStandard "Maybe")
    , ("a unit that stands for the empty type", lists <> "type Unit = Void\n\nboom :: IO Void\nboom = primIOPutStrLn \"a\"\n", notStandard "Unit")
    , ("a class that takes the name of the truth values", "class Bool a where\n    unused :: a\n\nsame = primIntEq 1 1\n", notStandard "Bool")
    , ("a record that takes the name of the truth values", "record Bool :: Type where { constructor MkBool; field :: Void }\n\nsame :: Bool\nsame = primIntEq 1 1\n", notStandard "Bool")
    , ("a string without lists", "word = \"\"\n", notStandard "List")
    , ("a comparison where there are no truth values", noTruth <> "noBool :: Bool -> Void\nnoBool b = case b of {}\n\nboom :: Void\nboom = noBool (primIntEq 1 1)\n", notStandard "Bool")
    , ("a comparison under its operator", noTruth <> "same :: Bool\nsame = 1 == 1\n", notStandard "Bool")
    , ("an ordering under its operator", noTruth <> "less :: Bool\nless = 1.0 < 2.0\n", notStandard "Bool")
    , ("a comparison where truth takes a proof", heavyTruth <> "same :: Bool\nsame = primIntEq 1 1\n", notStandard "Bool")
    , ("a primitive that is passed on", noTruth <> "use :: (Int -> Int -> Bool) -> Bool\nuse f = f 1 1\n\nsame :: Bool\nsame = use primIntEq\n", notStandard "Bool")
    , ("an index where there is no optional value", lists <> "data Maybe (a :: Type) :: Type where {}\n\nfirst :: Maybe Char\nfirst = primStringIndex \"a\" 0\n", notStandard "Maybe")
    , ("an action where the unit type is empty", lists <> "data Unit :: Type where {}\n\nwrite :: IO Unit\nwrite = primIOPutStrLn \"a\"\n", notStandard "Unit")
    , ("a run where truth takes a proof", heavyTruth <> "proof = byRun False\n", notStandard "Bool")
    , ("a conversion where numbers have another constructor", "data Nat = Zero | Succ Nat | Many\n\ncount :: Int\ncount = primNatToInt Zero\n", notStandard "Nat")
    , ("a minus with another result", tagged <> "class Neg a where\n    negate :: a -> Tagged Nat\n\ninstance Neg (Tagged Void) where\n    negate t = Some Zero\n\nvalue :: Tagged Void\nvalue = - none\n", "Type mismatch")
    , ("a sum with another result", tagged <> "class Add a where\n    (+) :: a -> a -> Tagged Nat\n\ninstance Add (Tagged Void) where\n    (+) t s = Some Zero\n\nvalue :: Tagged Void\nvalue = none + none\n", "Type mismatch")
    , ("a comparison with another result", tagged <> "data Bool = False | True\n\nclass Ord a where\n    (<) :: a -> a -> Nat\n\ninstance Ord Nat where\n    (<) t s = Zero\n\nvalue :: Bool\nvalue = Zero < Zero\n", "Type mismatch")
    , ("an equality with another result", tagged <> "data Bool = False | True\n\nclass Eq a where\n    (==) :: a -> a -> Nat\n\ninstance Eq Nat where\n    (==) t s = Zero\n\nvalue :: Bool\nvalue = Zero == Zero\n", "Type mismatch")
    , ("a negation with another result", tagged <> "data Bool = False | True\n\nnot :: Bool -> Nat\nnot b = Zero\n\nvalue :: Bool\nvalue = 1 /= 2\n", "Type mismatch")
    , ("a negation that is not declared", "data Bool = False | True\n\nvalue :: Bool\nvalue = 1 /= 2\n", "Unbound variable: 'not'")
    , ("a tuple type over a pair in a larger universe", "data Pair (a :: Type) (b :: Type) :: Type 1 where\n    Pair :: a -> b -> Pair a b\n\nboth :: Type\nboth = (Int, Int)\n", "Type mismatch")
    , ("a tuple type over a pair of numbers", "data Pair (a :: Int) (b :: Int) :: Type where\n    Pair :: Pair a b\n\nboth :: Type\nboth = (Int, Int)\n", "Type mismatch")
    ]
  where
    notStandard name = "The datatype '" <> name <> "' is not the one"
    listName owner built = "The datatype '" <> owner <> "' cannot have the constructor '" <> built <> "'"
    neverEmpty = "data List (a :: Type) :: Type where\n    (:) :: a -> List a -> List a\n\n"
    noTruth = "data Bool :: Type where {}\n\n"
    heavyTruth = "data Bool :: Type where\n    True :: Void -> Bool\n    False :: Bool\n\n"

-- | the standard lists.
lists :: Text
lists = "data List a = [] | (:) a (List a)\n\n"

-- | numbers, and a family whose empty member has any type of label.
tagged :: Text
tagged = "data Nat = Zero | Succ Nat\n\ndata Tagged (a :: Type) = None | Some a\n\nnone :: Tagged Void\nnone = None\n\n"

-- | the classes behind the operators, with an instance for numbers.
classes :: Text
classes =
    Text.unlines
        [ "data Nat = Zero | Succ Nat"
        , ""
        , "data Bool = False | True"
        , ""
        , "not :: Bool -> Bool"
        , "not b = b"
        , ""
        , "class Eq a where"
        , "    (==) :: a -> a -> Bool"
        , ""
        , "instance Eq Nat where"
        , "    (==) t s = True"
        , ""
        , "class Add a where"
        , "    (+) :: a -> a -> a"
        , ""
        , "instance Add Nat where"
        , "    (+) t s = t"
        , ""
        , "class Ord a where"
        , "    (<) :: a -> a -> Bool"
        , ""
        , "instance Ord Nat where"
        , "    (<) t s = False"
        , ""
        ]

-- | the core gives a type to a literal or an operation only when every datatype in it has exactly the standard declaration.
testCoreShapes :: IO ()
testCoreShapes = do
    mapM_ (\(label, name, term) -> assert (isRight (infer standard [] term)) (label ++ " is refused over the standard " ++ name)) uses
    mapM_ (\(label, name, term) -> mapM_ (refused label name term) (changed name)) uses
    assert (infer emptyGlobalEnv [] word == Left (UnboundGlobal (DataRef (ident "List")))) "a string has a type without lists"
  where
    refused label name term (change, declared) = assert (infer (with name declared) [] term == Left (NonstandardData (ident name))) (label ++ " has a type over a datatype " ++ change)
    changed name =
        [ ("without constructors", (declarationOf name){coreDataConstructors = Map.empty})
        , ("with one more constructor", (declarationOf name){coreDataConstructors = Map.insert (ident "Other") (dataType name) (coreDataConstructors (declarationOf name))})
        , ("in a larger universe", (declarationOf name){coreDataType = raise (coreDataType (declarationOf name))})
        , ("whose parameter is an index", (declarationOf name){coreDataParameterCount = 1 - coreDataParameterCount (declarationOf name)})
        , ("with a constructor that takes a proof", (declarationOf name){coreDataConstructors = Map.map (Pi Explicit Void) (coreDataConstructors (declarationOf name))})
        ]
    raise kind = case kind of
        Pi visibility domain codomain -> Pi visibility domain (raise codomain)
        _ -> typeAt 1

-- | each term that uses a datatype by name, with that name.
uses :: [(String, String, Term)]
uses =
    [ ("a string", "List", word)
    , ("a comparison", "Bool", PrimitiveOp IntEq)
    , ("an index", "Maybe", PrimitiveOp StringIndex)
    , ("an action", "Unit", PrimitiveOp IOPutStr)
    , ("a conversion", "Nat", PrimitiveOp NatToInt)
    , ("a run", "Bool", ByRun (constructor "Bool" "True"))
    ]

-- | an operation is refused for each of its datatypes, and one without datatypes needs none.
testCoreUses :: IO ()
testCoreUses = do
    assert (isRight (infer emptyGlobalEnv [] (PrimitiveOp IntAdd))) "a sum of integers needs a datatype"
    assert (infer (with "List" emptyList) [] (PrimitiveOp StringEq) == Left (NonstandardData (ident "List"))) "a comparison of strings is typed over other lists"
    assert (infer (with "Bool" emptyBool) [] (PrimitiveOp StringEq) == Left (NonstandardData (ident "Bool"))) "a comparison of strings is typed over other truth values"
    assert (isRight (infer (with "Maybe" emptyList) [] (PrimitiveOp StringEq))) "an operation depends on a datatype that it does not use"
    assert (infer reversed [] (PrimitiveOp IntEq) == Left (NonstandardData (ident "Bool"))) "the core refuses a datatype whose constructor order differs"
    assert (infer reversedNat [] (PrimitiveOp NatToInt) == Left (NonstandardData (ident "Nat"))) "the core refuses reordered natural constructors"
    assert (infer reversedMaybe [] (PrimitiveOp StringIndex) == Left (NonstandardData (ident "Maybe"))) "the core refuses reordered optional constructors"
    assert (infer reversedList [] (Literal (LitString "")) == Left (NonstandardData (ident "List"))) "the core refuses reordered list constructors"
  where
    reversed = standard{globalDataConstructorOrder = Map.insert (ident "Bool") [ident "True", ident "False"] standardDataOrder}
    reversedNat = standard{globalDataConstructorOrder = Map.insert (ident "Nat") [ident "Succ", ident "Zero"] standardDataOrder}
    reversedMaybe = standard{globalDataConstructorOrder = Map.insert (ident "Maybe") [ident "Just", ident "Nothing"] standardDataOrder}
    reversedList = standard{globalDataConstructorOrder = Map.insert (ident "List") [ident ":", ident "[]"] standardDataOrder}
    emptyList = (declarationOf "List"){coreDataConstructors = Map.empty}
    emptyBool = (declarationOf "Bool"){coreDataConstructors = Map.empty}

-- | the empty string.
word :: Term
word = Literal (LitString "")

-- | the environment with the standard datatypes and the run fact of the probes.
standard :: GlobalEnv
standard =
    emptyGlobalEnv
        { globalDataDeclarations = standardData
        , globalDataConstructorOrder = standardDataOrder
        , globalRunFacts = Map.singleton (ident "fact") (constructor "Bool" "True")
        }

-- | the standard environment with one datatype declared in another way.
with :: String -> DataDecl -> GlobalEnv
with name declared = standard{globalDataDeclarations = Map.insert (ident name) declared (globalDataDeclarations standard)}

-- | a constructor of the environment.
constructor :: String -> String -> Term
constructor owner name = Global (ConstructorRef (ident owner) (ident name))
