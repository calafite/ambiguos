{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-24
-- modified: 2026-12-26

{- | the termination analysis of the core on environments built by hand.

no source text and no elaborator takes part, so what is tested is what the core decides alone: which
arguments are smaller, that a value of a variable type never is, and that a cycle through a type is
refused.
-}
module CoreTerminationTests (testCoreTermination) where

import AST (AxiomConstant (..), Identifier (..), Literal (..), PrimOp (..), PrimType (..), Visibility (..))
import Core.Syntax (CaseAlt (..), DataDecl (..), GlobalEnv (..), GlobalRef (..), Term (..), emptyGlobalEnv, typeSort)
import Core.Termination (unjustifiedDefinitions)
import Core.Validate (ValidationError (..), validateGlobalEnv)
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text
import Support (assert)

-- | run every group of environments.
testCoreTermination :: IO ()
testCoreTermination = do
    testVariableTypes
    testFieldTypes
    testAcceptedRecursion
    testIntegers
    testApplications
    testFunctionsInPlace
    testTypeCycles
    testSizeChange
    testAnalysisAlone

-- | an identifier from fixture text.
ident :: String -> Identifier
ident = Identifier . Text.pack

-- | a reference to a datatype of the fixtures.
dataType :: String -> Term
dataType = Global . DataRef . ident

-- | a reference to a definition of the fixtures.
definition :: String -> Term
definition = Global . DefinitionRef . ident

-- | a reference to a constructor of a datatype.
constructor :: String -> String -> Term
constructor owner name = Global (ConstructorRef (ident owner) (ident name))

-- | an application to explicit arguments.
apply :: Term -> [Term] -> Term
apply = foldl (Application Explicit)

-- | an explicit function type.
function :: Term -> Term -> Term
function = Pi Explicit

-- | an explicit lambda.
lambda :: Term -> Term -> Term
lambda = Lambda Explicit

-- | the type of an equation between two types of a sort.
equation :: Term -> Term -> Term -> Term
equation sort left right = apply Identity [sort, left, right]

-- | a datatype without parameters and with the given constructors.
plain :: Term -> [(String, Term)] -> DataDecl
plain kind constructors = DataDecl kind 0 (Map.fromList [(ident name, constructorType) | (name, constructorType) <- constructors])

-- | an alternative for a constructor that binds some fields.
alternative :: String -> String -> Int -> Term -> CaseAlt
alternative owner name = ConstructorAlt (ConstructorRef (ident owner) (ident name))

-- | an environment with the datatypes of the fixtures, some constants without a body and some definitions.
environment :: [(String, Term)] -> [(String, Term, Term)] -> GlobalEnv
environment assumed definitions =
    emptyGlobalEnv
        { globalDataDeclarations = Map.fromList [(ident name, declared) | (name, declared) <- fixtureTypes]
        , globalDataConstructorOrder =
            Map.fromList
                [ (ident "Bool", map ident ["False", "True"])
                , (ident "Nat", map ident ["Zero", "Succ"])
                ]
        , globalTypes = Map.fromList ([(ident name, declaredType) | (name, declaredType) <- assumed] ++ [(ident name, declaredType) | (name, declaredType, _) <- definitions])
        , globalDefinitions = Map.fromList [(ident name, body) | (name, _, body) <- definitions]
        }

-- | booleans, numbers, two propositions of different depth, two types of different depth, a wrapper with a parameter, and a mutual group.
fixtureTypes :: [(String, DataDecl)]
fixtureTypes =
    [ ("Bool", plain typeSort [("False", dataType "Bool"), ("True", dataType "Bool")])
    , ("Nat", plain typeSort [("Zero", dataType "Nat"), ("Succ", function (dataType "Nat") (dataType "Nat"))])
    , ("Truth", plain Prop [("TruthIntro", dataType "Truth")])
    , ("Wrap", plain Prop [("MkWrap", function (dataType "Truth") (dataType "Wrap"))])
    , ("Falsum", plain Prop [])
    , ("Unit", plain typeSort [("MkUnit", dataType "Unit")])
    , ("Unary", plain typeSort [("MkUnary", function (dataType "Unit") (dataType "Unary"))])
    , ("Pack", DataDecl (function typeSort typeSort) 1 (Map.singleton (ident "MkPack") (Pi Implicit typeSort (function (Bound 0) (apply (dataType "Pack") [Bound 1])))))
    , ("Forest", plain typeSort [("Empty", dataType "Forest"), ("Grow", function (dataType "Rose") (function (dataType "Forest") (dataType "Forest")))])
    , ("Rose", plain typeSort [("MkRose", function (dataType "Forest") (dataType "Rose"))])
    ]

-- | assert that the core accepts an environment.
accepts :: String -> GlobalEnv -> IO ()
accepts label env = assert (validateGlobalEnv env == Right ()) (label ++ ": " ++ show (validateGlobalEnv env))

-- | assert that the core refuses the recursion of the named definition, and nothing before it.
refuses :: String -> String -> GlobalEnv -> IO ()
refuses label name env =
    assert (validateGlobalEnv env == Left (NonTerminatingCoreDefinition (ident name))) (label ++ ": " ++ show (validateGlobalEnv env))

{- | recursion on a value of a variable type, with the equation as a hypothesis, as an axiom, and between types of data.
the body moves the value along the equation, so nothing but the termination analysis can object.
-}
testVariableTypes :: IO ()
testVariableTypes = do
    refuses "a value of a variable proposition" "descend" (environment [("same", equation Prop (dataType "Wrap") (dataType "Truth"))] [descendProp (definition "same")])
    refuses "the same with the axiom" "descend" (environment [] [("same", equation Prop (dataType "Wrap") (dataType "Truth"), extensionality), descendProp (definition "same")])
    refuses "a value of a variable type of data" "descend" (environment [("same", equation typeSort (dataType "Unary") (dataType "Unit"))] [descendData])
    refuses "a field declared with a parameter that is the datatype itself" "descend" (environment [("same", equation typeSort (packOf unit) unit)] [descendPack])
  where
    unit = dataType "Unit"
    packOf inner = apply (dataType "Pack") [inner]
    descendPack =
        ( "descend"
        , function typeSort (function (equation typeSort (packOf unit) (Bound 0)) (function (packOf (packOf (Bound 1))) (dataType "Nat")))
        , lambda typeSort . lambda (equation typeSort (packOf unit) (Bound 0)) . lambda (packOf (packOf (Bound 1))) $
            apply
                ( Case
                    (Bound 1)
                    (lambda typeSort (lambda (equation typeSort (packOf unit) (Bound 0)) (function (packOf (packOf (Bound 1))) (dataType "Nat"))))
                    [ ReflAlt . lambda (packOf (packOf (packOf unit))) $
                        Case
                            (Bound 0)
                            (lambda (packOf (packOf (packOf unit))) (dataType "Nat"))
                            [alternative "Pack" "MkPack" 1 (apply (definition "descend") [unit, definition "same", Bound 0])]
                    ]
                )
                [Bound 0]
        )
    extensionality =
        apply
            (Application Implicit (Application Implicit (Axiom AxiomPropext) (dataType "Wrap")) (dataType "Truth"))
            [ lambda (dataType "Wrap") (constructor "Truth" "TruthIntro")
            , lambda (dataType "Truth") (apply (constructor "Wrap" "MkWrap") [Bound 0])
            ]
    descendProp eq =
        ( "descend"
        , function Prop (function (equation Prop (dataType "Wrap") (Bound 0)) (function (Bound 1) (dataType "Falsum")))
        , descending Prop (dataType "Wrap") "Wrap" "MkWrap" (dataType "Truth") (dataType "Falsum") eq
        )
    descendData =
        ( "descend"
        , function typeSort (function (equation typeSort (dataType "Unary") (Bound 0)) (function (Bound 1) (dataType "Nat")))
        , descending typeSort (dataType "Unary") "Unary" "MkUnary" (dataType "Unit") (dataType "Nat") (definition "same")
        )

{- | a function of a type, an equation and a value of the type, which matches the equation, then the value, and calls itself on the field.
the match on the equation returns a function of the value, so the value has the refined type in the branch.
-}
descending :: Term -> Term -> String -> String -> Term -> Term -> Term -> Term
descending sort source owner name target result eq =
    lambda sort . lambda (equation sort source (Bound 0)) . lambda (Bound 1) $
        apply
            ( Case
                (Bound 1)
                (lambda sort (lambda (equation sort source (Bound 0)) (function (Bound 1) result)))
                [ReflAlt (lambda source (Case (Bound 0) (lambda source result) [alternative owner name 1 (apply (definition "descend") [target, eq, Bound 0])]))]
            )
            [Bound 0]

-- | a function over a datatype that matches its only argument.
matching :: Term -> Term -> [CaseAlt] -> Term
matching domain result alternatives = lambda domain (Case (Bound 0) (lambda domain result) alternatives)

-- | a field is smaller only when the declaration gives it a type of the group.
testFieldTypes :: IO ()
testFieldTypes = do
    let packed inner = apply (dataType "Pack") [inner]
        nat = dataType "Nat"
        unpack = ("unpack", function (packed nat) (function nat nat), lambda (packed nat) (lambda nat (Case (Bound 1) (lambda (packed nat) nat) [alternative "Pack" "MkPack" 1 (apply (definition "unpack") [Bound 2, Bound 0])])))
        crossed =
            [ ("ofUnary", function (dataType "Unary") nat, matching (dataType "Unary") nat [alternative "Unary" "MkUnary" 1 (apply (definition "ofUnit") [Bound 0])])
            , ("ofUnit", function (dataType "Unit") nat, lambda (dataType "Unit") (apply (definition "ofUnary") [apply (constructor "Unary" "MkUnary") [Bound 0]]))
            ]
    refuses "a field declared with the parameter of the datatype" "unpack" (environment [] [unpack])
    refuses "a field of an older datatype is not a size of the newer one" "ofUnary" (environment [] crossed)

-- | recursions that the analysis must keep: on numbers, across a mutual group, and on a constructor rebuilt from its fields.
testAcceptedRecursion :: IO ()
testAcceptedRecursion = do
    let nat = dataType "Nat"
        forest = dataType "Forest"
        rose = dataType "Rose"
        down = ("down", function nat nat, matching nat nat [alternative "Nat" "Zero" 0 (constructor "Nat" "Zero"), alternative "Nat" "Succ" 1 (apply (definition "down") [Bound 0])])
        sizeForest = ("sizeForest", function forest nat, matching forest nat [alternative "Forest" "Empty" 0 (constructor "Nat" "Zero"), alternative "Forest" "Grow" 2 (apply (definition "sizeRose") [Bound 1])])
        sizeRose = ("sizeRose", function rose nat, matching rose nat [alternative "Rose" "MkRose" 1 (apply (definition "sizeForest") [Bound 0])])
        rebuiltBody argument =
            lambda nat . lambda nat $
                Case
                    (Bound 1)
                    (lambda nat nat)
                    [ alternative "Nat" "Zero" 0 (constructor "Nat" "Zero")
                    , alternative "Nat" "Succ" 1 (Case (Bound 1) (lambda nat nat) [alternative "Nat" "Zero" 0 (constructor "Nat" "Zero"), alternative "Nat" "Succ" 1 (apply (definition "rebuilt") [apply (constructor "Nat" "Succ") [Bound 1], argument])])
                    ]
        rebuilt argument = ("rebuilt", function nat (function nat nat), rebuiltBody argument)
        succOf inner = apply (constructor "Nat" "Succ") [inner]
        emptyForest = constructor "Forest" "Empty"
        largerForest = apply (constructor "Forest" "Grow") [apply (constructor "Rose" "MkRose") [emptyForest], emptyForest]
        refilled argument =
            ( "refilled"
            , function nat (function forest (function nat nat))
            , lambda nat . lambda forest . lambda nat $
                Case
                    (Bound 2)
                    (lambda nat nat)
                    [ alternative "Nat" "Zero" 0 (constructor "Nat" "Zero")
                    , alternative "Nat" "Succ" 1 $
                        Case
                            (Bound 2)
                            (lambda forest nat)
                            [ alternative "Forest" "Empty" 0 (apply (definition "refilled") [Bound 0, largerForest, Bound 1])
                            , alternative "Forest" "Grow" 2 (apply (definition "refilled") [succOf argument, Bound 0, Bound 3])
                            ]
                    ]
            )
        zero = constructor "Nat" "Zero"
        onNumber target whenZero whenSucc = Case target (lambda nat nat) [alternative "Nat" "Zero" 0 whenZero, alternative "Nat" "Succ" 1 whenSucc]
        nested shallow deep other =
            ( "nested"
            , function nat (function nat nat)
            , lambda nat . lambda nat
                $ onNumber (Bound 1) zero
                $ onNumber (Bound 0) zero
                $ onNumber (Bound 0) (onNumber (Bound 2) (apply (definition "nested") [shallow, Bound 2]) zero)
                $ onNumber (Bound 3) (apply (definition "nested") [deep, Bound 3]) (apply (definition "nested") [other, Bound 4])
            )
    accepts "recursion on the predecessor" (environment [] [down])
    accepts "recursion across a mutual group" (environment [] [sizeForest, sizeRose])
    accepts "a rebuilt constructor beside a decrease" (environment [] [rebuilt (Bound 0)])
    accepts "a rebuilt number beside a smaller tree" (environment [] [refilled (Bound 2)])
    refuses "a constructor applied to another field than the matched one" "refilled" (environment [] [refilled (Bound 3)])
    refuses "a rebuilt constructor without a decrease" "rebuilt" (environment [] [rebuilt (Bound 2)])
    accepts "a smaller number rebuilt from the parts of its part" (environment [] [nested zero (succOf (succOf (Bound 0))) (Bound 2)])
    accepts "a smaller number rebuilt down to zero, beside another zero" (environment [] [nested (succOf zero) (Bound 1) (Bound 2)])
    refuses "the whole number rebuilt from the parts of its part" "nested" (environment [] [nested zero (succOf (succOf (succOf (Bound 0)))) (Bound 2)])
    refuses "the whole number rebuilt down to zero" "nested" (environment [] [nested (succOf (succOf zero)) (Bound 1) (Bound 2)])
    refuses "a number rebuilt over a part of another one" "nested" (environment [] [nested zero (Bound 1) (succOf (succOf (Bound 0)))])

-- | an integer decreases only where a comparison shows that it is above a literal, and only at the type of the integers.
testIntegers :: IO ()
testIntegers = do
    let int = PrimitiveType PTInt
        literal = Literal . LitInt
        minusOne index = apply (PrimitiveOp IntSub) [Bound index, literal 1]
        guarded whenAbove whenBelow =
            lambda int $
                Case
                    (apply (PrimitiveOp IntLe) [Bound 0, literal 0])
                    (lambda (dataType "Bool") int)
                    [alternative "Bool" "False" 0 whenAbove, alternative "Bool" "True" 0 whenBelow]
        sinking body = environment [] [("sinking", function int int, body)]
        call = apply (definition "sinking") [minusOne 0]
        disguised =
            ( "sinking"
            , function typeSort (function (equation typeSort int (Bound 0)) (function (Bound 1) int))
            , lambda typeSort . lambda (equation typeSort int (Bound 0)) . lambda (Bound 1) $
                apply
                    ( Case
                        (Bound 1)
                        (lambda typeSort (lambda (equation typeSort int (Bound 0)) (function (Bound 1) int)))
                        [ ReflAlt . lambda int $
                            Case
                                (apply (PrimitiveOp IntLe) [Bound 0, literal 0])
                                (lambda (dataType "Bool") int)
                                [ alternative "Bool" "False" 0 (apply (definition "sinking") [int, apply Reflexivity [typeSort, int], minusOne 0])
                                , alternative "Bool" "True" 0 (literal 0)
                                ]
                        ]
                    )
                    [Bound 0]
            )
    accepts "an integer above a literal" (sinking (guarded call (literal 0)))
    refuses "an integer below a literal" "sinking" (sinking (guarded (literal 0) call))
    refuses "an integer that nothing bounds" "sinking" (sinking (lambda int call))
    refuses "a value of a type equal to the integers" "sinking" (environment [] [disguised])

-- | a call with missing arguments is justified by the given ones alone.
testApplications :: IO ()
testApplications = do
    let nat = dataType "Nat"
        zero = constructor "Nat" "Zero"
        later = ("later", function (function nat nat) nat, lambda (function nat nat) (apply (Bound 0) [zero]))
        over scrutinee given =
            ( "partly"
            , function nat (function nat nat)
            , lambda nat (lambda nat (Case (Bound scrutinee) (lambda nat nat) [alternative "Nat" "Zero" 0 zero, alternative "Nat" "Succ" 1 (apply (definition "later") [apply (definition "partly") [Bound given]])]))
            )
        bare = ("bare", function nat nat, matching nat nat [alternative "Nat" "Zero" 0 zero, alternative "Nat" "Succ" 1 (apply (definition "later") [definition "bare"])])
    accepts "a partial application whose argument is smaller" (environment [] [later, over 1 0])
    refuses "a partial application that leaves the smaller argument out" "partly" (environment [] [later, over 0 2])
    refuses "a member named without arguments" "bare" (environment [] [later, bare])

{- | a function that is written in place and applied stands for its body with the arguments put in.
an argument that is smaller stays so inside the function, and each variable stands for its own argument.
-}
testFunctionsInPlace :: IO ()
testFunctionsInPlace = do
    let nat = dataType "Nat"
        zero = constructor "Nat" "Zero"
        call argument = apply (definition "inside") [argument]
        inside body = ("inside", function nat nat, matching nat nat [alternative "Nat" "Zero" 0 zero, alternative "Nat" "Succ" 1 body])
        matched result next = matching nat (function nat nat) [alternative "Nat" "Zero" 0 (lambda nat zero), alternative "Nat" "Succ" 1 (lambda nat (result next))]
        passing used = [alternative "Nat" "Zero" 0 (lambda nat (call used)), alternative "Nat" "Succ" 1 (lambda nat (call used))]
        whole argument = ("inside", function nat nat, lambda nat (apply (matched call argument) [Bound 0, zero]))
    accepts "a smaller argument of a function in place" (environment [] [inside (apply (lambda nat (call (Bound 0))) [Bound 0])])
    accepts "the smaller one of two arguments" (environment [] [inside (apply (lambda nat (lambda nat (call (Bound 0)))) [Bound 1, Bound 0])])
    accepts "a match inside a function in place that takes more arguments" (environment [] [whole (Bound 1)])
    accepts "a smaller argument that a match passes on" (environment [] [inside (apply (matching nat (function nat nat) (passing (Bound 0))) [Bound 0, Bound 0])])
    refuses "a larger argument that a match passes on" "inside" (environment [] [inside (apply (matching nat (function nat nat) (passing (Bound 0))) [Bound 0, Bound 1])])
    refuses "an argument that is not smaller" "inside" (environment [] [inside (apply (lambda nat (call (Bound 0))) [Bound 1])])
    refuses "the other one of two arguments" "inside" (environment [] [inside (apply (lambda nat (lambda nat (call (Bound 1)))) [Bound 1, Bound 0])])
    refuses "the argument beside the match" "inside" (environment [] [whole (Bound 0)])

-- | a definition whose own type needs it is refused, since the type would have to make sense first.
testTypeCycles :: IO ()
testTypeCycles = do
    let nat = dataType "Nat"
        code = ("code", typeSort, Case (definition "witness") (lambda nat typeSort) [alternative "Nat" "Zero" 0 nat, alternative "Nat" "Succ" 1 nat])
        witness = ("witness", apply (lambda typeSort nat) [definition "code"], constructor "Nat" "Zero")
    refuses "two definitions that meet in a type" "code" (environment [] [code, witness])

-- | a loop through several calls needs one parameter that keeps getting smaller.
testSizeChange :: IO ()
testSizeChange = do
    let nat = dataType "Nat"
        zero = constructor "Nat" "Zero"
        binary name body = (name, function nat (function nat nat), lambda nat (lambda nat (Case (Bound 1) (lambda nat nat) [alternative "Nat" "Zero" 0 zero, alternative "Nat" "Succ" 1 body])))
    accepts "arguments that change places while one gets smaller" (environment [] [binary "turn" (apply (definition "turn") [Bound 1, Bound 0])])
    refuses "arguments that change places while one is rebuilt" "turn" (environment [] [binary "turn" (apply (definition "turn") [Bound 1, apply (constructor "Nat" "Succ") [Bound 0]])])

{- | the analysis without the type checker in front of it, on definitions that are not well typed.
the type checker would refuse them, so each one shows that a guard of the analysis holds on its own:
a field of an older datatype is not a subtree, and sizes of two groups do not compare.
-}
testAnalysisAlone :: IO ()
testAnalysisAlone = do
    let nat = dataType "Nat"
        unary = dataType "Unary"
        ownField = ("onUnary", function unary nat, matching unary nat [alternative "Unary" "MkUnary" 1 (apply (definition "onUnary") [Bound 0])])
        toUnit = ("toUnit", function nat nat, matching nat nat [alternative "Nat" "Succ" 1 (apply (definition "toNat") [Bound 0])])
        toNat = ("toNat", function (dataType "Unit") nat, lambda (dataType "Unit") (apply (definition "toUnit") [Bound 0]))
    assert (unjustifiedDefinitions (environment [] [ownField]) == [ident "onUnary"]) "a field of an older datatype is not a subtree"
    assert (unjustifiedDefinitions (environment [] [toUnit, toNat]) == [ident "toNat", ident "toUnit"]) "sizes of two groups do not compare"
    assert (unjustifiedDefinitions (environment [] [miscounted]) == [ident "miscounted"]) "a pattern with another number of fields than the declaration gives no subtree"
    mapM_ (\(label, body) -> assert (unjustifiedDefinitions (environment [] [("placed", function nat nat, lambda nat body)]) == [ident "placed"]) ("a call in " ++ label)) places
  where
    miscounted = ("miscounted", function (dataType "Forest") (dataType "Nat"), matching (dataType "Forest") (dataType "Nat") [alternative "Forest" "Grow" 1 (apply (definition "miscounted") [Bound 0])])
    whole = apply (definition "placed") [Bound 0]
    below = apply (definition "placed") [Bound 1]
    zero = constructor "Nat" "Zero"
    motive = lambda (dataType "Nat") (dataType "Nat")
    places =
        [ ("the domain of a lambda", lambda whole zero)
        , ("the body of a lambda", lambda typeSort below)
        , ("the domain of a product", function whole typeSort)
        , ("the result of a product", function typeSort below)
        , ("the type of a local definition", Let whole zero zero)
        , ("the value of a local definition", Let typeSort whole zero)
        , ("the scope of a local definition", Let typeSort zero below)
        , ("a scrutinee", Case whole motive [])
        , ("a motive", Case zero whole [])
        , ("the alternative of a constructor", Case zero motive [alternative "Nat" "Succ" 1 below])
        , ("the alternative of a literal", Case zero motive [LiteralAlt (LitInt 0) whole])
        , ("the default alternative", Case zero motive [DefaultAlt whole])
        , ("the alternative of an equation", Case zero motive [ReflAlt whole])
        , ("a run", ByRun whole)
        , ("an argument", apply zero [whole])
        , ("the head of an application", apply (lambda typeSort below) [zero])
        , ("the domain of a lambda that a match hands an argument to", apply (Case zero motive [DefaultAlt (lambda whole zero)]) [zero])
        ]
