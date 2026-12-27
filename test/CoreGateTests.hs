{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-26

module CoreGateTests (testCoreGate) where

import qualified AST
import AST (Expression (MetaVar, Universe, Variable), Identifier (..), UniverseLevel (..), Visibility (..))
import Core.Error (CoreError (..))
import Core.Finding (CoreFinding (..), coreErrorFinding, lowerFinding, validationFinding)
import Core.Gate (coreFailures, verifyExpression, verifyModuleContext)
import Core.Level (Level (..))
import Core.Lower (LowerError (..), lowerCheckedContextCollecting)
import Core.Syntax (DataDecl (..), GlobalEnv (..), GlobalRef (..), Term (..), emptyGlobalEnv, typeAt, typeSort)
import Core.Validate (ValidationError (..), collectGlobalEnvErrors)
import Data.Either (isLeft)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import Parser (parseProgram)
import Support (assert, orFail)
import TypeChecker (Context (..), Goal (..), checkStatements)

-- | a definition the core cannot lower, because its result mentions the value of a match at a built index.
limitSource :: Text
limitSource =
    Text.unlines
        [ "data Held :: Bool -> Type where"
        , "    Holds :: Nat -> Held True"
        , "    Lacks :: Held False"
        , ""
        , "data Copy :: Held True -> Type where"
        , "    MkCopy :: (h :: Held True) -> Nat -> Copy h"
        , ""
        , "copied :: (h :: Held True) -> Copy h"
        , "copied (Holds n) = MkCopy (Holds n) n"
        , ""
        , "content :: {h :: Held True} -> Copy h -> Nat"
        , "content (MkCopy h n) = n"
        , ""
        , "kept :: Nat"
        , "kept = Succ Zero"
        ]

-- | a valid program whose proof-irrelevant path comparisons previously exhausted conversion.
jLoopSource :: Text
jLoopSource =
    Text.unlines
        [ "data Truth :: Prop where"
        , "    TruthIntro :: Truth"
        , ""
        , "Every :: Prop"
        , "Every = (a :: Prop) -> a -> a"
        , ""
        , "delta :: Every -> Every"
        , "delta z = z (Every -> Every) (\\x -> x) z"
        , ""
        , "omega :: Every"
        , "omega = \\a x -> J Prop (Every -> Every) (\\p _ -> p) delta a (propext (\\_ -> x) (\\_ -> delta))"
        , ""
        , "Omega :: Every"
        , "Omega = delta omega"
        , ""
        , "ident :: Every"
        , "ident = \\a x -> x"
        , ""
        , "Rel :: Every -> Every -> Prop"
        , "Rel _ _ = Truth"
        , ""
        , "liftA :: Quot Every Rel -> Nat"
        , "liftA q = Quot.lift Every Rel Nat (\\_ -> Zero) (\\_ _ _ -> Refl Nat Zero) q"
        , ""
        , "liftB :: Quot Every Rel -> Nat"
        , "liftB q = Quot.lift Every Rel Nat (\\_ -> Zero) (\\_ _ _ -> Refl Nat Zero) q"
        , ""
        , "claim :: Id Nat (liftA (Omega (Quot Every Rel) (Quot.mk Every Rel ident))) (liftB (Omega (Quot Every Rel) (Quot.mk Every Rel ident)))"
        , "claim = Refl Nat (liftA (Omega (Quot Every Rel) (Quot.mk Every Rel ident)))"
        ]

-- | a constructor field whose identity motive mentions an open binder.
openFieldSource :: Text
openFieldSource =
    Text.unlines
        [ "data Hold :: Type 1 where"
        , "    MkHold :: (a :: Type) -> (x :: a) -> (p :: Id a x x) -> J a x (\\_ _ -> Type) Nat x p -> Hold"
        ]

-- | a recursive definition whose constructor field uses an open identity motive.
openRecursiveSource :: Text
openRecursiveSource =
    Text.unlines
        [ "data Hold :: Type 1 where"
        , "    Stop :: Hold"
        , "    MkHold :: (a :: Type) -> (x :: a) -> (p :: Id a x x) -> J a x (\\_ _ -> Type) Nat x p -> Hold -> Hold"
        , ""
        , "size :: Hold -> Nat"
        , "size Stop = Zero"
        , "size (MkHold _ _ _ _ rest) = Succ (size rest)"
        ]

-- | build a proof case whose proposition depends on the matched index.
indexedMatchSource :: Text -> Text -> Text
indexedMatchSource constructorName familyDefinition =
    Text.unlines
        [ "data Falsum :: Prop where {}"
        , ""
        , "data T :: Nat -> Prop where"
        , "    " <> constructorName <> " :: (n :: Nat) -> T Zero"
        , ""
        , "onlyAtZero :: Nat -> Prop"
        , familyDefinition
        , ""
        , "indexIsZero :: (n :: Nat) -> T n -> onlyAtZero n"
        , "indexIsZero n h = case h of"
        , "    " <> constructorName <> " _ -> Refl Nat Zero"
        ]

-- | a partial decision is used inside a computed proposition family.
partialMatchSource :: Text
partialMatchSource =
    Text.unlines
        [ "data Falsum :: Prop where {}"
        , ""
        , "data T :: Nat -> Prop where"
        , "    T :: (n :: Nat) -> T Zero"
        , ""
        , "partial choose :: Nat -> Bool"
        , "choose n = True"
        , ""
        , "onlyAtZero :: Nat -> Prop"
        , "onlyAtZero n = if choose n then Id Nat Zero Zero else Falsum"
        , ""
        , "indexIsZero :: (n :: Nat) -> T n -> onlyAtZero n"
        , "indexIsZero n h = case h of"
        , "    T _ -> Refl Nat Zero"
        ]

-- | the result family is defined by separate clauses.
clauseFamily :: Text
clauseFamily = Text.unlines ["onlyAtZero Zero = Id Nat Zero Zero", "onlyAtZero (Succ _) = Falsum"]

-- | the result family is defined by a case expression.
caseFamily :: Text
caseFamily = Text.unlines ["onlyAtZero n = case n of", "    Zero -> Id Nat Zero Zero", "    Succ _ -> Falsum"]

-- | a false indexed proposition derived from the valid match control.
v1VoidSource :: Text
v1VoidSource =
    Text.unlines
        [ "data Falsum :: Prop where {}"
        , ""
        , "data T :: Nat -> Prop where"
        , "    T :: (n :: Nat) -> T Zero"
        , ""
        , "onlyAtZero :: Nat -> Prop"
        , "onlyAtZero Zero = Id Nat Zero Zero"
        , "onlyAtZero (Succ _) = Falsum"
        , ""
        , "indexIsZero :: (n :: Nat) -> T n -> onlyAtZero n"
        , "indexIsZero n h = case h of"
        , "    T _ -> Refl Nat Zero"
        , ""
        , "castT :: T Zero -> T (Succ Zero)"
        , "castT x = x"
        , ""
        , "falsum :: Falsum"
        , "falsum = indexIsZero (Succ Zero) (castT (T Zero))"
        , ""
        , "bad :: Void"
        , "bad = case falsum of {}"
        ]

-- | a definition whose stored value is replaced by an ill typed one below.
tamperSource :: Text
tamperSource = "universeHolder :: Type 1\nuniverseHolder = Type\n"

-- | runs every check of the core gate on contexts built over the prelude.
testCoreGate :: Context -> IO ()
testCoreGate preludeContext = do
    limitContext <- checkSource "limit" preludeContext limitSource
    tamperContext <- checkSource "tamper" preludeContext tamperSource
    jLoopContext <- checkSource "J proof loop" preludeContext jLoopSource
    fieldContext <- checkSource "open J motive field" preludeContext openFieldSource
    recursiveContext <- checkSource "open J motive recursive field" preludeContext openRecursiveSource
    resultMatchContext <- checkSource "computed proposition case" preludeContext (indexedMatchSource "T" clauseFamily)
    renamedMatchContext <- checkSource "renamed constructor computed proposition case" preludeContext (indexedMatchSource "MkT" clauseFamily)
    caseMatchContext <- checkSource "case-defined proposition case" preludeContext (indexedMatchSource "T" caseFamily)
    v1Statements <- orFail "v1 void parse" (parseProgram v1VoidSource)
    partialStatements <- orFail "partial result parse" (parseProgram partialMatchSource)
    assert (verifyModuleContext [] jLoopContext == Right ()) "a J proof comparison into Prop does not unfold its non-reflexive proof"
    assert (verifyModuleContext [] fieldContext == Right ()) "a constructor field with an open J motive passes the Core"
    assert (verifyModuleContext [] recursiveContext == Right ()) "a recursive constructor field with an open J motive passes the Core"
    assert (verifyModuleContext [] resultMatchContext == Right ()) "a computed proposition result accepts the valid T match"
    assert (verifyModuleContext [] renamedMatchContext == Right ()) "a computed proposition result accepts a renamed constructor"
    assert (verifyModuleContext [] caseMatchContext == Right ()) "a case-defined proposition result accepts the valid match"
    assert (isLeft (checkStatements preludeContext v1Statements)) "the wrong branch type for a computed index stays refused"
    assert (isLeft (checkStatements preludeContext partialStatements)) "a result proposition that uses a partial function stays refused"
    testModuleGate preludeContext limitContext tamperContext
    testExpressionGate preludeContext
    testCollection limitContext
    testNothingHidden preludeContext
    testClassification

-- | parses and checks a source text over a context, stopping the suite on a failure.
checkSource :: String -> Context -> Text -> IO Context
checkSource label context source = do
    statements <- orFail (label ++ " parse") (parseProgram source)
    (updated, _, _) <- orFail label (checkStatements context statements)
    pure updated

-- | the gate runs on a context without propositions and refuses every failure, also a form that the core cannot read.
testModuleGate :: Context -> Context -> Context -> IO ()
testModuleGate preludeContext limitContext tamperContext = do
    assert (verifyModuleContext [] preludeContext == Right ()) "the prelude passes the gate"
    assert (either (Text.isInfixOf "in 'copied': the core needs a variable") (const False) (verifyModuleContext [] limitContext)) ("a program with a definition that the core cannot read passes the gate, or the refusal does not say so: " ++ show (verifyModuleContext [] limitContext))
    assert (length (coreFailures limitContext) == 1) "the one form that the core cannot read is not one failure"
    assert (null (coreFailures tamperContext)) "a program that the core reads has a failure"
    let wrongType = tamperContext{contextTypes = Map.insert (Identifier "universeHolder") (Universe TypeLevel) (contextTypes tamperContext)}
    assert (verifyModuleContext [] tamperContext == Right ()) "a well typed universe definition passes the gate"
    assert (isLeft (verifyModuleContext [] wrongType)) "a stored value that only mismatches in its universe stops a program without propositions"
    let stored value = tamperContext{contextTypes = Map.insert (Identifier "universeHolder") (Variable (Identifier "Nat")) (contextTypes tamperContext), contextValues = Map.insert (Identifier "universeHolder") value (contextValues tamperContext)}
        without field = tamperContext{contextValues = Map.delete (Identifier field) (contextValues tamperContext)}
    assert (verifyModuleContext [] (stored (Variable (Identifier "Zero"))) == Right ()) "a stored number at the type of numbers passes the gate"
    assert (isLeft (verifyModuleContext [] (stored (Variable (Identifier "True"))))) "a stored value of another type stops a program without propositions"
    assert (isLeft (verifyModuleContext [] (stored (Variable (Identifier "universeHolder"))))) "a stored value that loops stops a program without propositions"
    assert (isLeft (verifyModuleContext [] (without "universeHolder"))) "a name with a type and no value stops a program without propositions"
    let unsolved = tamperContext{contextTypes = Map.insert (Identifier "kept") (Variable (Identifier "Nat")) (contextTypes tamperContext), contextValues = Map.insert (Identifier "kept") (MetaVar 77) (contextValues tamperContext)}
    assert (isLeft (verifyModuleContext [] unsolved)) "an unsolved metavariable that reaches the core stops a program without propositions"
    assert (verifyModuleContext [reportedGoal 77] unsolved == Right ()) "a metavariable that is a reported goal does not"

-- | a goal with the given metavariable number and nothing else of interest.
reportedGoal :: Int -> Goal
reportedGoal number = Goal number Nothing (Variable (Identifier "Nat")) [] [] []

-- | the gate runs on every expression, whether or not it mentions propositions.
testExpressionGate :: Context -> IO ()
testExpressionGate preludeContext = do
    let natType = Variable (Identifier "Nat")
        typeOfTypes = Universe TypeLevel
    assert (verifyExpression [] preludeContext (Variable (Identifier "Zero")) natType == Right ()) "a well typed expression passes the gate"
    let binder = Identifier "x"
        identityOfNumbers = AST.Lambda Explicit binder (Just natType) (Variable binder)
        wrongArgument = AST.Application Explicit (AST.Lambda Explicit binder (Just typeOfTypes) (Variable binder)) typeOfTypes
    assert (isLeft (verifyExpression [] preludeContext (Variable (Identifier "Zero")) (Variable (Identifier "Bool")))) "an expression whose stated type is another one stops the gate"
    assert (isLeft (verifyExpression [] preludeContext identityOfNumbers (AST.Pi Explicit (Identifier "n") natType (Variable (Identifier "Bool"))))) "a function whose stated type has another result stops the gate"
    assert (verifyExpression [] preludeContext identityOfNumbers (AST.Pi Explicit (Identifier "n") natType natType) == Right ()) "a function with its own type passes the gate"
    assert (isLeft (verifyExpression [] preludeContext (Variable (Identifier "Zero")) (AST.Application Explicit (AST.Lambda Explicit binder (Just natType) natType) (Variable (Identifier "True"))))) "a stated type that is wrong inside and computes to the right one stops the gate"
    assert (isLeft (verifyExpression [] preludeContext (Variable (Identifier "Zero")) (MetaVar 5))) "an unsolved metavariable in the type of an expression stops the gate"
    assert (verifyExpression [reportedGoal 5] preludeContext (Variable (Identifier "Zero")) (MetaVar 5) == Right ()) "a reported goal in the type of an expression does not"
    assert (isLeft (verifyExpression [] preludeContext wrongArgument typeOfTypes)) "an application wrong only in a universe stops the gate"
    assert (isLeft (verifyExpression [] preludeContext (AST.Application Explicit (Variable (Identifier "Succ")) (Variable (Identifier "True"))) natType)) "an application to an argument of another type stops the gate"
    assert (isLeft (verifyExpression [] preludeContext (MetaVar 5) natType)) "an unsolved metavariable in an expression stops the gate"
    assert (verifyExpression [reportedGoal 5] preludeContext (MetaVar 5) natType == Right ()) "a reported goal in an expression does not"

-- | the lowering and the validation keep going after a failure.
testCollection :: Context -> IO ()
testCollection limitContext = do
    let (failures, environment) = lowerCheckedContextCollecting limitContext
    assert (map fst failures == [Just (Identifier "copied")]) "exactly the match on the held number fails to lower"
    assert (Map.member (Identifier "copied") (globalTypes environment)) "a definition that does not lower keeps its type"
    assert (Map.notMember (Identifier "copied") (globalDefinitions environment)) "a definition that does not lower loses its body"
    assert (Map.member (Identifier "kept") (globalDefinitions environment)) "the other definitions are still lowered"
    let twoBad =
            emptyGlobalEnv
                { globalTypes = Map.fromList [(Identifier "f", typeSort), (Identifier "g", typeSort)]
                , globalDefinitions = Map.fromList [(Identifier "f", typeAt 3), (Identifier "g", typeAt 4)]
                }
    assert (length (collectGlobalEnvErrors twoBad) == 2) "the validation reports every ill typed definition"

{- | a failure never hides another one: each phase of the validation runs on every item whatever the
phases before it found, and a datatype that cannot be lowered does not empty the environment.
each group has a failure of an early phase beside one of a later phase.
-}
testNothingHidden :: Context -> IO ()
testNothingHidden preludeContext = do
    let findings environment = map validationFinding (collectGlobalEnvErrors environment)
        looping = withDefinition "loop" typeSort (global "loop") emptyGlobalEnv
        illTyped = withDefinition "bad" typeSort (Lambda Explicit typeSort (Bound 0)) emptyGlobalEnv
        negative = plainData [("MkNegative", Pi Explicit (Pi Explicit (dataRef "Negative") (dataRef "Negative")) (dataRef "Negative"))]
        selfIndexed = DataDecl (Pi Explicit Prop Prop) 0 (Map.singleton (Identifier "MkSelf") (Pi Explicit Prop (Application Explicit (dataRef "Self") (Application Explicit (dataRef "Self") (Bound 0)))))
        addData name declaration environment = environment{globalDataDeclarations = Map.insert (Identifier name) declaration (globalDataDeclarations environment)}
        positivityFailures environment = [name | NonStrictlyPositive name _ _ <- collectGlobalEnvErrors environment]
        resultFailures environment = [name | DatatypeInResultArgument name _ _ <- collectGlobalEnvErrors environment]
    assert (map findingIsGoal (findings looping) == [False]) "a definition that loops is not one failure"
    assert (map findingIsGoal (findings illTyped) == [False]) "an ill typed definition is not one failure"
    assert (positivityFailures (addData "Negative" negative looping) == [Identifier "Negative"]) "a loop does not hide a datatype that is not strictly positive"
    assert (positivityFailures (addData "Negative" negative illTyped) == [Identifier "Negative"]) "an ill typed definition does not hide a datatype that is not strictly positive"
    assert (resultFailures (addData "Self" selfIndexed illTyped) == [Identifier "Self"]) "an ill typed definition does not hide a datatype in the index of its own result"
    assert (elem (NonTerminatingCoreDefinition (Identifier "loop")) (collectGlobalEnvErrors (withDefinition "bad" typeSort (Lambda Explicit typeSort (Bound 0)) looping))) "an ill typed definition does not hide a loop"
    testUnreadIsNamed preludeContext
    testItemsOfOnePhase
    testLoweringKeepsGoing preludeContext

-- | a mismatch between terms that mention a definition the core could not read stops the module and names that definition.
testUnreadIsNamed :: Context -> IO ()
testUnreadIsNamed preludeContext = do
    computed <- checkSource "computed" preludeContext (limitSource <> "\ncomputes :: Id Nat (content (copied (Holds Zero))) Zero\ncomputes = Refl Nat Zero\n")
    assert (isLeft (verifyModuleContext [] computed)) "a statement about a definition the core did not read passes"
    assert (any ("the core could not read 'copied'" `Text.isInfixOf`) (coreFailures computed)) ("the refusal of the statement does not name the definition without a body: " ++ show (coreFailures computed))

-- | a definition of the fixtures added to an environment.
withDefinition :: Text -> Term -> Term -> GlobalEnv -> GlobalEnv
withDefinition name declaredType body environment =
    environment
        { globalTypes = Map.insert (Identifier name) declaredType (globalTypes environment)
        , globalDefinitions = Map.insert (Identifier name) body (globalDefinitions environment)
        }

-- | a reference to a definition of the fixtures.
global :: Text -> Term
global = Global . DefinitionRef . Identifier

-- | a reference to a datatype of the fixtures.
dataRef :: Text -> Term
dataRef = Global . DataRef . Identifier

-- | a datatype without parameters in the lowest type universe.
plainData :: [(Text, Term)] -> DataDecl
plainData constructors = DataDecl typeSort 0 (Map.fromList [(Identifier name, constructorType) | (name, constructorType) <- constructors])

-- | one phase reports every item that fails, and every field and constructor of a datatype.
testItemsOfOnePhase :: IO ()
testItemsOfOnePhase = do
    let errorsOf datatypes = collectGlobalEnvErrors emptyGlobalEnv{globalDataDeclarations = Map.fromList [(Identifier name, declaration) | (name, declaration) <- datatypes]}
        negative owner constructor = (constructor, Pi Explicit (Pi Explicit (dataRef owner) (dataRef owner)) (dataRef owner))
        twoNegative = [("First", plainData [negative "First" "MkFirst"]), ("Second", plainData [negative "Second" "MkSecond", negative "Second" "MkThird"])]
        large = plainData [("MkLarge", Pi Explicit (dataRef "Missing") (Pi Explicit typeSort (dataRef "Large"))), ("MkOther", Pi Explicit (typeAt 2) (dataRef "Large"))]
        loops = withDefinition "one" typeSort (global "one") (withDefinition "two" typeSort (global "two") emptyGlobalEnv)
        facts = emptyGlobalEnv{globalRunFacts = Map.fromList [(Identifier "first", typeSort), (Identifier "second", typeSort)]}
        witnesses = emptyGlobalEnv{globalTypes = Map.fromList [(Identifier "first", typeAt 2), (Identifier "second", typeAt 2)], globalPartialWitnesses = Map.fromList [(Identifier "first", Prop), (Identifier "second", Prop)]}
    assert (length [() | NonStrictlyPositive{} <- errorsOf twoNegative] == 3) "every constructor that is not strictly positive is reported"
    assert (length [() | ConstructorFieldUniverseTooLarge{} <- errorsOf [("Large", large)]] == 2) "a field that cannot be read hides neither the next field nor the next constructor"
    assert (all ((`elem` collectGlobalEnvErrors loops) . NonTerminatingCoreDefinition . Identifier) ["one", "two"]) "every loop is reported"
    assert (length [() | InvalidRunFact{} <- collectGlobalEnvErrors facts] == 2) "every invalid run is reported"
    assert (length [() | InvalidPartialWitness{} <- collectGlobalEnvErrors witnesses] == 2) "every invalid witness is reported"

-- | a datatype with a constructor type the core cannot read keeps its kind, and the rest of the context is still checked.
testLoweringKeepsGoing :: Context -> IO ()
testLoweringKeepsGoing preludeContext = do
    checked <- checkSource "datatype" preludeContext "data Holder :: Type where\n    MkHolder :: Nat -> Holder\n    MkSecond :: Holder\n\nuniverseHolder :: Type 1\nuniverseHolder = Type\n"
    let unreadable = AST.Pi Explicit (Identifier "x") (AST.Hole Nothing) (Variable (Identifier "Holder"))
        tampered = checked{contextTypes = Map.insert (Identifier "MkHolder") unreadable (contextTypes checked)}
        wrongUniverse = tampered{contextTypes = Map.insert (Identifier "universeHolder") (Universe TypeLevel) (contextTypes tampered)}
        (failures, environment) = lowerCheckedContextCollecting tampered
    assert (map fst failures == [Just (Identifier "Holder")]) ("only the datatype fails to lower, and the failure names it: " ++ show failures)
    assert (Map.member (Identifier "universeHolder") (globalDefinitions environment)) "the definitions are still lowered"
    assert (fmap (Map.keys . coreDataConstructors) (Map.lookup (Identifier "Holder") (globalDataDeclarations environment)) == Just [Identifier "MkSecond"]) "the datatype keeps its kind and the constructor that lowers"
    assert (length (coreFailures tampered) == 1 && isLeft (verifyModuleContext [] tampered)) "an unreadable datatype alone is not one failure that stops the module"
    assert (length (coreFailures wrongUniverse) == 2) "an unreadable datatype hides a mismatch of universes"

{- | which failures stop a program: every one, whatever the reason.
a construct that the lowering cannot read and an exhausted step budget are errors like a mismatch, and
only a hole that was reported as a goal is not one.
-}
testClassification :: IO ()
testClassification = do
    let name = Identifier "d"
        natType = Variable (Identifier "Nat")
        mismatch = TypeMismatch typeSort (Pi Explicit typeSort typeSort)
        stops = not . findingIsGoal . validationFinding
        inPlaces failure = [InvalidGlobalType name failure, InvalidGlobalDefinition name failure, InvalidDataType name failure, InvalidConstructorType name name failure, InvalidPartialWitness name failure, InvalidPartialBody name failure, InvalidRunFact name failure]
        refusals = [NonTerminatingCoreDefinition name, UnjustifiedGlobalAxiom name, DefinitionWithoutType name, ConstructorFieldUniverseTooLarge name name (LevelNumeral 2) (LevelSucc LevelZero), NonStrictlyPositive name name name, DuplicateGlobalName name [], CyclicPartialWitness name]
    assert (all stops (inPlaces ConversionFuelExhausted)) "an exhausted budget does not stop a program"
    assert (all stops (inPlaces mismatch)) "a mismatch does not stop a program"
    assert (all stops (inPlaces (MissingCaseAlternatives name []))) "a match without an alternative does not stop a program"
    assert (all stops refusals) "another failure of the validation does not stop a program"
    assert (not (any (findingIsGoal . coreErrorFinding) [mismatch, ConversionFuelExhausted])) "a failure in an expression does not stop it"
    let isGoal goals = findingIsGoal . lowerFinding (Set.fromList goals) Nothing
        unread = [UnsupportedExpression natType, UnsupportedUniverse TypeLevel, MissingLambdaDomain name, MissingLetType name, MissingCaseMotive natType, UnsupportedCaseTarget natType, UnsupportedDependentCase natType, UnsupportedCaseBranch (AST.CaseBranch AST.PatWild [] []), UnsupportedCaseIndex natType, ShadowedCaseIndex name, UnsupportedReflBranches []]
        inconsistent = [MissingConstructorType name name, AmbiguousConstructorOwner name [], AmbiguousGlobalReference name, MissingCaseTargetType name, CaseConstructorMismatch name name, UnsupportedConstructorBinders name]
    assert (not (isGoal [] (UnsupportedExpression (MetaVar 3)))) "an unsolved metavariable passes for a goal"
    assert (not (isGoal [4] (UnsupportedExpression (MetaVar 3)))) "an unsolved metavariable passes for another goal"
    assert (isGoal [3] (UnsupportedExpression (MetaVar 3))) "a reported goal is not known as one"
    assert (not (isGoal [] (UnsupportedUniverse (UVar 0)))) "a level variable passes for a goal"
    assert (not (any (isGoal [3]) (unread ++ inconsistent))) "a form that the lowering cannot read passes for a goal"
