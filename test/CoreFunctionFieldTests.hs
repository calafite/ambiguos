-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-23
module CoreFunctionFieldTests (testCoreFunctionFields) where

import AST (Identifier (..), Literal (..), PrimType (..), Visibility (..))
import Core.Syntax (CaseAlt (..), DataDecl (..), GlobalEnv (..), GlobalRef (..), Term (..), emptyGlobalEnv)
import Core.Validate (ValidationError (..), validateGlobalEnv)
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text
import Support (assert)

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

-- | a reference to a constructor together with its owner.
constructor :: String -> String -> Term
constructor owner name = Global (ConstructorRef (ident owner) (ident name))

-- | a reference to a definition by name.
definition :: String -> Term
definition = Global . DefinitionRef . ident

-- | an application with explicit visibility.
apply :: Term -> Term -> Term
apply = Application Explicit

-- | a function type with explicit visibility.
function :: Term -> Term -> Term
function = Pi Explicit

-- | a datatype with no parameters and the given constructors.
declaration :: [(String, Term)] -> DataDecl
declaration constructors = DataDecl typeSort 0 (Map.fromList [(ident name, constructorType) | (name, constructorType) <- constructors])

-- | trees whose branches are a function from the integers to trees.
tree :: DataDecl
tree = declaration [("Leaf", dataType "Tree"), ("Branch", function (function int (dataType "Tree")) (dataType "Tree"))]

-- | a pair of datatypes where the function field of the first returns the second.
alpha, beta :: DataDecl
alpha = declaration [("MkAlpha", function (function int (dataType "Beta")) (dataType "Alpha"))]
beta = declaration [("MkBeta", function (dataType "Alpha") (dataType "Beta"))]

-- | trees whose branch holds an integer and a function from integers to trees.
labelled :: DataDecl
labelled = declaration [("Node", function int (function (function int (dataType "Labelled")) (dataType "Labelled")))]

-- | a function from trees to integers that matches the tree and runs the given body in the branch, where the children are the innermost variable.
overTree :: Term -> Term
overTree branchBody =
    Lambda Explicit (dataType "Tree") $
        Case
            (Bound 0)
            (Lambda Explicit (dataType "Tree") int)
            [ ConstructorAlt (ConstructorRef (ident "Tree") (ident "Leaf")) 0 (Literal (LitInt 0))
            , ConstructorAlt (ConstructorRef (ident "Tree") (ident "Branch")) 1 branchBody
            ]

-- | an environment with the tree datatype and one definition over it.
treeEnvironment :: String -> Term -> GlobalEnv
treeEnvironment name branchBody =
    emptyGlobalEnv
        { globalDataDeclarations = Map.singleton (ident "Tree") tree
        , globalTypes = Map.singleton (ident name) (function (dataType "Tree") int)
        , globalDefinitions = Map.singleton (ident name) (overTree branchBody)
        }

-- | checks that the core accepts recursion through a function field and refuses every call that is not smaller.
testCoreFunctionFields :: IO ()
testCoreFunctionFields = do
    let children = Bound 0
        applied = apply children (Literal (LitInt 0))
        call argument = apply (definition "depth") argument
    assert (validateGlobalEnv (treeEnvironment "depth" (call applied)) == Right ()) "a call on a function field applied to an argument is smaller"
    assert
        (validateGlobalEnv (treeEnvironment "depth" (call (apply children (call applied)))) == Right ())
        "a smaller call inside the argument of a smaller call is accepted"
    assert
        (validateGlobalEnv (treeEnvironment "depth" (call (apply children (call (apply (constructor "Tree" "Branch") children))))) == Left (NonTerminatingCoreDefinition (ident "depth")))
        "a call whose argument contains a call on the rebuilt tree is refused"
    assert
        (validateGlobalEnv (treeEnvironment "depth" (call (apply (constructor "Tree" "Branch") children))) == Left (NonTerminatingCoreDefinition (ident "depth")))
        "a call on the tree rebuilt from its function field is refused"
    assert
        (validateGlobalEnv (treeEnvironment "depth" (call (apply (constructor "Tree" "Branch") (Lambda Explicit int (apply (Bound 1) (Bound 0)))))) == Left (NonTerminatingCoreDefinition (ident "depth")))
        "a call on a new tree made from the function field is refused"
    assert
        (validateGlobalEnv (treeEnvironment "depth" (call (Bound 1))) == Left (NonTerminatingCoreDefinition (ident "depth")))
        "a call on the tree itself is refused"
    testOtherTypes
    testLabelledField
    testAppliedCase
    testUnfoldedField

-- | a function field that does not return the datatype that owns it gives no decrease.
testOtherTypes :: IO ()
testOtherTypes = do
    let alphaDepth = Lambda Explicit (dataType "Alpha") (Case (Bound 0) (Lambda Explicit (dataType "Alpha") int) [ConstructorAlt (ConstructorRef (ident "Alpha") (ident "MkAlpha")) 1 (apply (definition "betaDepth") (apply (Bound 0) (Literal (LitInt 0))))])
        betaDepth = Lambda Explicit (dataType "Beta") (Case (Bound 0) (Lambda Explicit (dataType "Beta") int) [ConstructorAlt (ConstructorRef (ident "Beta") (ident "MkBeta")) 1 (apply (definition "alphaDepth") (Bound 0))])
        environment =
            emptyGlobalEnv
                { globalDataDeclarations = Map.fromList [(ident "Alpha", alpha), (ident "Beta", beta)]
                , globalTypes = Map.fromList [(ident "alphaDepth", function (dataType "Alpha") int), (ident "betaDepth", function (dataType "Beta") int)]
                , globalDefinitions = Map.fromList [(ident "alphaDepth", alphaDepth), (ident "betaDepth", betaDepth)]
                }
    assert (validateGlobalEnv environment == Left (NonTerminatingCoreDefinition (ident "alphaDepth"))) "a function field that returns another datatype gives no decrease"

-- | a field that precedes the function field keeps the positions of the fields right.
testLabelledField :: IO ()
testLabelledField = do
    let depth =
            Lambda Explicit (dataType "Labelled") $
                Case
                    (Bound 0)
                    (Lambda Explicit (dataType "Labelled") int)
                    [ConstructorAlt (ConstructorRef (ident "Labelled") (ident "Node")) 2 (apply (definition "depthLabelled") (apply (Bound 0) (Bound 1)))]
        environment =
            emptyGlobalEnv
                { globalDataDeclarations = Map.singleton (ident "Labelled") labelled
                , globalTypes = Map.singleton (ident "depthLabelled") (function (dataType "Labelled") int)
                , globalDefinitions = Map.singleton (ident "depthLabelled") depth
                }
    assert (validateGlobalEnv environment == Right ()) "the function field is found after a field that holds data"

-- | a match on the integer zero whose only alternative opens with a lambda of the given domain, applied to an argument.
appliedCase :: Term -> Term -> Term -> Term
appliedCase domain body argument =
    apply (Case (Literal (LitInt 0)) (Lambda Explicit int (function domain int)) [DefaultAlt (Lambda Explicit domain body)]) argument

-- | a match applied to an argument keeps what is known of the argument for the variable that the alternative binds to it.
testAppliedCase :: IO ()
testAppliedCase = do
    let children = Bound 0
        wholeTree = Bound 1
        call argument = apply (definition "depth") argument
        childrenFunction = function int (dataType "Tree")
    assert
        (validateGlobalEnv (treeEnvironment "depth" (appliedCase childrenFunction (call (apply (Bound 0) (Literal (LitInt 0)))) children)) == Right ())
        "the variable bound to a function field by an applied match is a function field"
    assert
        (validateGlobalEnv (treeEnvironment "depth" (appliedCase (dataType "Tree") (call (Bound 0)) wholeTree)) == Left (NonTerminatingCoreDefinition (ident "depth")))
        "the variable bound to the whole tree by an applied match is not smaller"
    testAppliedOtherOwner

-- | an applied match that binds a field returning another datatype gives no decrease either.
testAppliedOtherOwner :: IO ()
testAppliedOtherOwner = do
    let alphaDepth =
            Lambda Explicit (dataType "Alpha") $
                Case
                    (Bound 0)
                    (Lambda Explicit (dataType "Alpha") int)
                    [ConstructorAlt (ConstructorRef (ident "Alpha") (ident "MkAlpha")) 1 (appliedCase (function int (dataType "Beta")) (apply (definition "betaDepth") (apply (Bound 0) (Literal (LitInt 0)))) (Bound 0))]
        betaDepth =
            Lambda Explicit (dataType "Beta") (Case (Bound 0) (Lambda Explicit (dataType "Beta") int) [ConstructorAlt (ConstructorRef (ident "Beta") (ident "MkBeta")) 1 (apply (definition "alphaDepth") (Bound 0))])
        environment =
            emptyGlobalEnv
                { globalDataDeclarations = Map.fromList [(ident "Alpha", alpha), (ident "Beta", beta)]
                , globalTypes = Map.fromList [(ident "alphaDepth", function (dataType "Alpha") int), (ident "betaDepth", function (dataType "Beta") int)]
                , globalDefinitions = Map.fromList [(ident "alphaDepth", alphaDepth), (ident "betaDepth", betaDepth)]
                }
    assert (validateGlobalEnv environment == Left (NonTerminatingCoreDefinition (ident "alphaDepth"))) "a field bound by an applied match that returns another datatype gives no decrease"

-- | the definition that turns a type into the functions from the integers to it, as a type and a body.
overDefinition :: (Identifier, (Term, Term))
overDefinition = (ident "over", (function typeSort typeSort, Lambda Explicit typeSort (function int (Bound 1))))

-- | an environment with the definition of the functions into a type and the given datatypes and definitions.
overEnvironment :: [(String, DataDecl)] -> [(String, Term, Term)] -> GlobalEnv
overEnvironment datatypes definitions =
    emptyGlobalEnv
        { globalDataDeclarations = Map.fromList [(ident name, declared) | (name, declared) <- datatypes]
        , globalTypes = Map.fromList ((fst overDefinition, fst (snd overDefinition)) : [(ident name, declaredType) | (name, declaredType, _) <- definitions])
        , globalDefinitions = Map.fromList ((fst overDefinition, snd (snd overDefinition)) : [(ident name, body) | (name, _, body) <- definitions])
        }

-- | a field whose type is a definition that unfolds to a function is a function field, and one that unfolds to a function into another datatype is not.
testUnfoldedField :: IO ()
testUnfoldedField = do
    let over argument = apply (definition "over") argument
        unfoldedTree = declaration [("Leaf", dataType "Tree"), ("Go", function (over (dataType "Tree")) (dataType "Tree"))]
        depth =
            Lambda Explicit (dataType "Tree") $
                Case
                    (Bound 0)
                    (Lambda Explicit (dataType "Tree") int)
                    [ ConstructorAlt (ConstructorRef (ident "Tree") (ident "Leaf")) 0 (Literal (LitInt 0))
                    , ConstructorAlt (ConstructorRef (ident "Tree") (ident "Go")) 1 (apply (definition "depth") (apply (Bound 0) (Literal (LitInt 0))))
                    ]
        accepted = overEnvironment [("Tree", unfoldedTree)] [("depth", function (dataType "Tree") int, depth)]
        overAlpha = declaration [("MkAlpha", function (over (dataType "Beta")) (dataType "Alpha"))]
        alphaDepth = Lambda Explicit (dataType "Alpha") (Case (Bound 0) (Lambda Explicit (dataType "Alpha") int) [ConstructorAlt (ConstructorRef (ident "Alpha") (ident "MkAlpha")) 1 (apply (definition "betaDepth") (apply (Bound 0) (Literal (LitInt 0))))])
        betaDepth = Lambda Explicit (dataType "Beta") (Case (Bound 0) (Lambda Explicit (dataType "Beta") int) [ConstructorAlt (ConstructorRef (ident "Beta") (ident "MkBeta")) 1 (apply (definition "alphaDepth") (Bound 0))])
        refused =
            overEnvironment
                [("Alpha", overAlpha), ("Beta", beta)]
                [("alphaDepth", function (dataType "Alpha") int, alphaDepth), ("betaDepth", function (dataType "Beta") int, betaDepth)]
    assert (validateGlobalEnv accepted == Right ()) ("a call through a field whose type unfolds to a function is smaller: " ++ show (validateGlobalEnv accepted))
    assert (validateGlobalEnv refused == Left (NonTerminatingCoreDefinition (ident "alphaDepth"))) "a field that unfolds to a function into another datatype gives no decrease"
