{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-23
module CoreDictionaryTests (testCoreDictionaries) where

import AST (Identifier (..), Literal (..), PrimType (..), Visibility (..))
import Core.Syntax (CaseAlt (..), DataDecl (..), GlobalEnv (..), GlobalRef (..), Term (..), emptyGlobalEnv)
import Core.Validate (ValidationError (..), validateGlobalEnv)
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import qualified Data.Text as Text
import ProbeSupport (assertAccepted)
import Support (assert)
import TypeChecker (Context)

-- | creates an identifier from source text for the core fixtures.
ident :: String -> Identifier
ident = Identifier . Text.pack

-- | the lowest type universe.
typeSort :: Term
typeSort = Sort (-1)

-- | the machine integer type.
int :: Term
int = PrimitiveType PTInt

-- | a reference to a datatype by name.
dataType :: String -> Term
dataType = Global . DataRef . ident

-- | a reference to a definition by name.
definition :: String -> Term
definition = Global . DefinitionRef . ident

-- | an application with explicit visibility.
apply :: Term -> Term -> Term
apply = Application Explicit

-- | a function type with explicit visibility.
function :: Term -> Term -> Term
function = Pi Explicit

-- | trees whose branches are a function from the integers to trees.
tree :: DataDecl
tree =
    DataDecl
        typeSort
        0
        ( Map.fromList
            [ (ident "Leaf", dataType "Tree")
            , (ident "Branch", function (function int (dataType "Tree")) (dataType "Tree"))
            ]
        )

-- | a record of two functions from trees to integers, the shape of the dictionary of a class with two methods.
methods :: DataDecl
methods = DataDecl typeSort 0 (Map.fromList [(ident "MkMethods", function methodType (function methodType (dataType "Methods")))])

-- | the type of one method.
methodType :: Term
methodType = function (dataType "Tree") int

-- | the function that reads the field at the given position of a record of methods, where the last field is position zero.
projection :: Int -> Term
projection position =
    Lambda Explicit (dataType "Methods") $
        Case
            (Bound 0)
            (Lambda Explicit (dataType "Methods") methodType)
            [ConstructorAlt (ConstructorRef (ident "Methods") (ident "MkMethods")) 2 (Bound position)]

{- | a method that matches the tree and runs the given body in the branch, where the children are the innermost variable and the tree is the next one.
a leaf gives zero.
-}
method :: Term -> Term
method branchBody =
    Lambda Explicit (dataType "Tree") $
        Case
            (Bound 0)
            (Lambda Explicit (dataType "Tree") int)
            [ ConstructorAlt (ConstructorRef (ident "Tree") (ident "Leaf")) 0 (Literal (LitInt 0))
            , ConstructorAlt (ConstructorRef (ident "Tree") (ident "Branch")) 1 branchBody
            ]

-- | the call of the first or the second method of the constant that holds both, on an argument.
callFirst, callSecond :: Term -> Term
callFirst argument = apply (apply (definition "first") (definition "instance")) argument
callSecond argument = apply (apply (definition "second") (definition "instance")) argument

-- | an environment where the constant that holds both methods is built from the given two methods.
environmentOf :: Term -> Term -> GlobalEnv
environmentOf firstMethod secondMethod =
    emptyGlobalEnv
        { globalDataDeclarations = Map.fromList [(ident "Tree", tree), (ident "Methods", methods)]
        , globalTypes =
            Map.fromList
                [ (ident "first", function (dataType "Methods") methodType)
                , (ident "second", function (dataType "Methods") methodType)
                , (ident "instance", dataType "Methods")
                ]
        , globalDefinitions =
            Map.fromList
                [ (ident "first", projection 1)
                , (ident "second", projection 0)
                , (ident "instance", apply (apply (Global (ConstructorRef (ident "Methods") (ident "MkMethods"))) firstMethod) secondMethod)
                ]
        }

-- | the children of the tree that a method matched, and the tree itself, as seen in the branch.
children, wholeTree :: Term
children = Bound 0
wholeTree = Bound 1

-- | the first child of the tree.
firstChild :: Term
firstChild = apply children (Literal (LitInt 0))

-- | the source of classes whose instances call their own methods, which the elaborator and the core must both accept.
acceptedSources :: [(String, Text)]
acceptedSources =
    [
        ( "a method of an instance that calls itself on a smaller argument"
        , Text.unlines
            [ "data Tree1 :: Type where"
            , "    Leaf1 :: Tree1"
            , "    Branch1 :: (Nat -> Tree1) -> Tree1"
            , ""
            , "class Depth a where"
            , "    depthC :: a -> Nat"
            , "    sizeC :: a -> Nat"
            , ""
            , "instance Depth Tree1 where"
            , "    depthC Leaf1 = Zero"
            , "    depthC (Branch1 c) = Succ (depthC (c Zero))"
            , "    sizeC t = Zero"
            ]
        )
    ,
        ( "a method of an instance over the numbers that calls itself on the predecessor"
        , Text.unlines
            [ "class Counter a where"
            , "    countC :: a -> Nat"
            , "    otherC :: a -> Nat"
            , ""
            , "instance Counter Nat where"
            , "    countC Zero = Zero"
            , "    countC (Succ n) = Succ (countC n)"
            , "    otherC t = Zero"
            ]
        )
    ,
        ( "two methods of an instance that call each other and end"
        , Text.unlines
            [ "class Parity a where"
            , "    evenC :: a -> Bool"
            , "    oddC :: a -> Bool"
            , ""
            , "instance Parity Nat where"
            , "    evenC Zero = True"
            , "    evenC (Succ n) = oddC n"
            , "    oddC Zero = False"
            , "    oddC (Succ n) = evenC n"
            ]
        )
    ]

-- | check that a method of a constant that builds a record can call itself on a smaller argument, and no other call.
testCoreDictionaries :: Context -> IO ()
testCoreDictionaries preludeContext = do
    mapM_ (assertAccepted preludeContext) acceptedSources
    testSmallerCalls
    testRefusedCalls

-- | calls on a child of the tree end, through the record or between the two methods.
testSmallerCalls :: IO ()
testSmallerCalls = do
    assert
        (validateGlobalEnv (environmentOf (method (callFirst firstChild)) (method (Literal (LitInt 0)))) == Right ())
        "a method that reads itself from the record on a child ends"
    assert
        (validateGlobalEnv (environmentOf (method (callSecond wholeTree)) (method (callFirst firstChild))) == Right ())
        "two methods that call each other, one of them on a child, end"

-- | a call on the tree itself, on a rebuilt tree or between the methods without a child is refused, and so is a call that names another record.
testRefusedCalls :: IO ()
testRefusedCalls = do
    let refusedFirst = Left (NonTerminatingCoreDefinition (ident "instance#field0"))
    assert
        (validateGlobalEnv (environmentOf (method (callFirst wholeTree)) (method (Literal (LitInt 0)))) == refusedFirst)
        "a method that reads itself from the record on the tree itself is refused"
    assert
        (validateGlobalEnv (environmentOf (method (callSecond wholeTree)) (method (callFirst wholeTree))) == refusedFirst)
        "two methods that call each other on the same tree are refused"
    assert
        (validateGlobalEnv (environmentOf (method (callFirst (apply (Global (ConstructorRef (ident "Tree") (ident "Branch"))) children))) (method (Literal (LitInt 0)))) == refusedFirst)
        "a method that reads itself from the record on a rebuilt tree is refused"
