{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-24
-- modified: 2026-12-24

{- | a datatype may not occur in the arguments of the type its constructors return, nor in its own
kind. the elaborator is tested on source text and the core on environments built by hand, since the
core has to refuse them without any help from the elaborator.
-}
module DeclarationOrderTests (testDeclarationOrder) where

import AST (Identifier (..), Visibility (..))
import Core.Syntax (DataDecl (..), GlobalEnv (..), GlobalRef (..), Term (..), emptyGlobalEnv, typeSort)
import Core.Validate (ValidationError (..), validateGlobalEnv)
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import qualified Data.Text as Text
import ProbeSupport (assertAccepted, assertRejected, checkText)
import Support (assert)
import TypeChecker (Context)

-- | run the probes of both checkers.
testDeclarationOrder :: Context -> IO ()
testDeclarationOrder preludeContext = do
    base <- checkText "declaration order preamble" preludeContext preamble
    mapM_ (assertAccepted base) acceptedProbes
    mapM_ (assertRejected base) [(label, source, "Invalid return type") | (label, source) <- rejectedProbes]
    mapM_ (\(label, source) -> assertRejected base (label, source, "Unbound variable")) unboundProbes
    testCoreAccepted
    testCoreResultArguments
    testCoreKinds
    testCoreHiddenOccurrences

-- | a false proposition and a definition that hides its argument.
preamble :: Text
preamble =
    Text.unlines
        [ "data Falsum :: Prop where {}"
        , ""
        , "twice :: (Prop -> Prop) -> Prop -> Prop"
        , "twice f p = f (f p)"
        ]

-- | datatypes whose result arguments only use earlier names, a variable or a parameter.
acceptedProbes :: [(String, Text)]
acceptedProbes =
    [ ("an earlier datatype in the index", "data Inner :: Prop -> Prop where\n    MkInner :: (p :: Prop) -> Inner p\n\ndata Outer :: Prop -> Prop where\n    MkOuter :: (p :: Prop) -> Outer (Inner p)\n    MkFalse :: Outer Falsum\n")
    , ("a parameter applied in the index", "data Steps (f :: Prop -> Prop) :: Prop -> Prop where\n    MkSteps :: (p :: Prop) -> (p -> Falsum) -> Steps f (f p)\n")
    , ("a recursive field at another index", "data Even :: Nat -> Prop where\n    EvenZero :: Even Zero\n    EvenNext :: (n :: Nat) -> Even n -> Even (Succ (Succ n))\n")
    , ("a mutual group with separate indices", "data EvenM :: Nat -> Prop where\n    EvenStart :: EvenM Zero\n    EvenStep :: (n :: Nat) -> OddM n -> EvenM (Succ n)\n\ndata OddM :: Nat -> Prop where\n    OddStep :: (n :: Nat) -> EvenM n -> OddM (Succ n)\n")
    ]

-- | datatypes that occur in the index of their own constructor, plainly or behind another construct.
rejectedProbes :: [(String, Text)]
rejectedProbes =
    [ ("the family at its own index", "data Self :: Prop -> Prop where\n    MkSelf :: (p :: Prop) -> (p -> Falsum) -> Self (Self p)\n")
    , ("behind a definition", "data Self :: Prop -> Prop where\n    MkSelf :: (p :: Prop) -> Self (twice Self p)\n")
    , ("behind a let", "data Self :: Prop -> Prop where\n    MkSelf :: (p :: Prop) -> (let r = Self p in Self r)\n")
    , ("inside data", "data Self :: List Prop -> Prop where\n    MkSelf :: Self (Self [] : [])\n")
    , ("under a lambda", "data Self :: (Prop -> Prop) -> Prop where\n    MkSelf :: Self (\\p -> Self (\\q -> p))\n")
    , ("in a type universe", "data Self :: Type 1 -> Type 1 where\n    MkSelf :: Self (Self Type)\n")
    , ("a partner of a mutual group", "data West :: Prop -> Prop where\n    MkWest :: (p :: Prop) -> West (East p)\n\ndata East :: Prop -> Prop where\n    MkEast :: (p :: Prop) -> West p -> East p\n")
    , ("partners that meet only in their indices", "data West :: Prop -> Prop where\n    MkWest :: (p :: Prop) -> West (East p)\n\ndata East :: Prop -> Prop where\n    MkEast :: (p :: Prop) -> East (West p)\n")
    , ("the paradox with propext", "data Self :: Prop -> Prop where\n    MkSelf :: (p :: Prop) -> (p -> Falsum) -> Self (Self p)\n\ninvert :: (k :: Prop) -> Self k -> (c :: Prop) -> ((p :: Prop) -> (p -> Falsum) -> Id Prop k (Self p) -> c) -> c\ninvert k (MkSelf p n) c use = use p n (Refl Prop (Self p))\n")
    ]

-- | the elaborator checks a kind before the name of the datatype exists.
unboundProbes :: [(String, Text)]
unboundProbes =
    [ ("a datatype in its own kind", "data Loop :: Loop -> Type where\n    MkLoop :: Nat\n")
    , ("a constructor of a partner in a kind", "data Codes :: Type where\n    CodeZero :: Codes\n    CodeStep :: Meaning CodeZero -> Codes\n\ndata Meaning :: Codes -> Type where\n    MkMeaning :: (c :: Codes) -> Meaning c\n")
    ]

-- | an identifier from fixture text.
ident :: String -> Identifier
ident = Identifier . Text.pack

-- | a reference to a datatype of the fixtures.
dataType :: String -> Term
dataType = Global . DataRef . ident

-- | an application with an explicit argument.
apply :: Term -> Term -> Term
apply = Application Explicit

-- | an explicit function type.
function :: Term -> Term -> Term
function = Pi Explicit

-- | a family over propositions with one constructor of the given type.
family :: Term -> DataDecl
family constructorType = DataDecl (function Prop Prop) 0 (Map.singleton (ident "Mk") constructorType)

-- | an environment with the given datatypes, constant types and definitions.
environment :: [(String, DataDecl)] -> [(String, Term)] -> [(String, Term)] -> GlobalEnv
environment datatypes types definitions =
    emptyGlobalEnv
        { globalDataDeclarations = named datatypes
        , globalTypes = named types
        , globalDefinitions = named definitions
        }
  where
    named entries = Map.fromList [(ident name, entry) | (name, entry) <- entries]

-- | the core accepts a family whose index mentions another datatype that exists before it.
testCoreAccepted :: IO ()
testCoreAccepted = do
    let inner = family (function Prop (apply (dataType "Inner") (Bound 0)))
        outer = DataDecl (function Prop Prop) 0 (Map.singleton (ident "MkOuter") (function Prop (apply (dataType "Outer") (apply (dataType "Inner") (Bound 0)))))
    assert (validateGlobalEnv (environment [("Inner", inner), ("Outer", outer)] [] []) == Right ()) "the core accepts an earlier datatype in the index of a result"

-- | the core refuses the group in the arguments of a result, plainly, behind a definition and through a partner.
testCoreResultArguments :: IO ()
testCoreResultArguments = do
    let self argument = apply (dataType "Self") argument
        plain = environment [("Self", family (function Prop (self (self (Bound 0)))))] [] []
        aliased =
            environment
                [("Self", family (function Prop (self (apply (Global (DefinitionRef (ident "outer"))) (Bound 0)))))]
                [("alias", function Prop Prop), ("outer", function Prop Prop)]
                [("alias", Lambda Explicit Prop (self (Bound 0))), ("outer", Lambda Explicit Prop (apply (Global (DefinitionRef (ident "alias"))) (Bound 0)))]
        left = DataDecl (function Prop Prop) 0 (Map.singleton (ident "MkLeft") (function Prop (apply (dataType "Left") (apply (dataType "Right") (Bound 0)))))
        right = DataDecl (function Prop Prop) 0 (Map.singleton (ident "MkRight") (function Prop (apply (dataType "Right") (apply (dataType "Left") (Bound 0)))))
    assert (validateGlobalEnv plain == Left (DatatypeInResultArgument (ident "Self") (ident "Mk") (DataRef (ident "Self")))) "the core refuses a family at its own index"
    assert (validateGlobalEnv aliased == Left (DatatypeInResultArgument (ident "Self") (ident "Mk") (DefinitionRef (ident "outer")))) "the core refuses a family behind two definitions in its own index"
    assert (validateGlobalEnv (environment [("Left", left), ("Right", right)] [] []) == Left (DatatypeInResultArgument (ident "Left") (ident "MkLeft") (DataRef (ident "Right")))) "the core refuses two families that index each other"

-- | the core refuses a datatype whose kind needs the datatype, through the constructors of another one or through a definition.
testCoreKinds :: IO ()
testCoreKinds = do
    let codes = DataDecl typeSort 0 (Map.fromList [(ident "CodeZero", dataType "Codes"), (ident "CodeStep", function (dataType "Codes") (function (apply (dataType "Meaning") (Bound 0)) (dataType "Codes")))])
        meaning = DataDecl (function (dataType "Codes") typeSort) 0 Map.empty
        hidden = DataDecl (function (Global (DefinitionRef (ident "domain"))) typeSort) 0 Map.empty
        throughDefinition = environment [("Codes", codes{coreDataConstructors = Map.singleton (ident "CodeZero") (dataType "Codes")}), ("Hidden", hidden)] [("domain", typeSort)] [("domain", constantFamily)]
        constantFamily = apply (Lambda Explicit (function (function (dataType "Codes") typeSort) typeSort) (dataType "Codes")) (Lambda Explicit (function (dataType "Codes") typeSort) (dataType "Codes"))
    assert (validateGlobalEnv throughDefinition == Right ()) "the core accepts a kind over an earlier definition"
    assert (isKindFailure "Meaning" (validateGlobalEnv (environment [("Codes", codes), ("Meaning", meaning)] [] []))) "the core refuses a kind over a datatype that needs the family"

-- | tells whether validation refused the kind of the named datatype, whatever name it reports.
isKindFailure :: String -> Either ValidationError () -> Bool
isKindFailure name result = case result of
    Left (DatatypeInOwnKind owner _) -> owner == ident name
    _ -> False

-- | positivity sees a datatype behind one of its constructors and behind the type of a constant without a body.
testCoreHiddenOccurrences :: IO ()
testCoreHiddenOccurrences = do
    let self = dataType "Tree"
        start = Global (ConstructorRef (ident "Tree") (ident "Start"))
        tree step = DataDecl typeSort 0 (Map.fromList [(ident "Start", self), (ident "Step", step)])
        mark = DataDecl (function self typeSort) 0 Map.empty
        behindConstructor = environment [("Tree", tree (function (apply (dataType "Mark") start) self)), ("Mark", mark)] [] []
        behindConstant = environment [("Tree", tree (function self (function (apply (Global (DefinitionRef (ident "assumed"))) (Bound 0)) self)))] [("assumed", function self typeSort)] []
        refused = Left (NonStrictlyPositive (ident "Tree") (ident "Step") (ident "Tree"))
    assert (validateGlobalEnv behindConstructor == refused) "a field about a constructor of the datatype is refused"
    assert (validateGlobalEnv behindConstant == refused) "a field built by a constant over the datatype is refused"
