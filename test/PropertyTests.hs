{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-11-29
-- modified: 2026-12-26

module PropertyTests (
    testProperties,
    closedLambdaTerm,
    openLambdaTerm,
    wellTypedIntExpression,
    natural,
    stripLocations,
    knownFailures
  ) where

import AST (CaseBranch (..), Expression (..), Guard (..), GuardedRhs (..), Identifier (..), Literal (..), PrimType (..), Visibility (..), recordUpdateBinder)
import qualified Control.Exception as Exception
import Control.Monad (unless, when)
import Control.Monad.State (State, evalState, state)
import Data.List (nubBy)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import Data.Word (Word64)
import Evaluation (Value (..), areDefinitionallyEqual, emptyEnvironment, evaluate, normalize)
import FloatLiteral (floatFromNumber)
import Generator (Generator, Seed (..), chooseInt, elementOf, frequency, listOfLength, resize, runGenerator, sized, smaller)
import Parser (defaultFixityEnv, negationOperation, parseExpression)
import Pretty (formatterConfig, prettyExpression, prettyExpressionWith)
import Substitution (alphaEquivalent, freeVariables, substitute)
import System.CPUTime (getCPUTime)
import System.Exit (exitFailure)
import TypeChecker (Context (..), synthesize)

data Trial = Trial
    { trialInput :: String
    , trialFailure :: Maybe String
    }

data Property = Property
    { propertyName :: String
    , propertySeed :: Word64
    , propertyCases :: Int
    , propertySize :: Int
    , propertyTrial :: Generator Trial
    }

data Counterexample = Counterexample
    { counterexampleCase :: Int
    , counterexampleInput :: String
    , counterexampleDetail :: String
    }

-- Properties listed here fail because of library defects; they are reported without failing the run.
knownFailures :: [String]
knownFailures = []

forAll :: Generator input -> (input -> String) -> (input -> Maybe String) -> Generator Trial
forAll generator render verdict = fmap (\input -> Trial (render input) (verdict input)) generator

holds :: String -> Bool -> Maybe String
holds _ True = Nothing
holds violated False = Just violated

firstFailure :: [Maybe String] -> Maybe String
firstFailure verdicts = case [violated | Just violated <- verdicts] of
    violated : _ -> Just violated
    [] -> Nothing

findCounterexample :: Property -> IO (Maybe Counterexample)
findCounterexample property = attempt 1 (Seed (propertySeed property))
  where
    attempt caseNumber seed
        | caseNumber > propertyCases property = pure Nothing
        | otherwise = do
            let (trial, nextSeed) = runGenerator (propertyTrial property) (propertySize property) seed
            outcome <- Exception.try (Exception.evaluate (forceVerdict (trialFailure trial)))
            case outcome of
                Right Nothing -> attempt (caseNumber + 1) nextSeed
                Right (Just violated) -> pure (Just (Counterexample caseNumber (trialInput trial) violated))
                Left exception -> pure (Just (Counterexample caseNumber (trialInput trial) ("threw " ++ show (exception :: Exception.SomeException))))
    forceVerdict verdict = length (maybe "" id verdict) `seq` verdict

describeCounterexample :: Property -> Counterexample -> String
describeCounterexample property counterexample =
    "property " ++ propertyName property
        ++ ": counterexample " ++ counterexampleInput counterexample
        ++ " (seed " ++ show (propertySeed property)
        ++ ", case " ++ show (counterexampleCase counterexample) ++ ")\n    "
        ++ counterexampleDetail counterexample

runProperty :: Property -> IO Bool
runProperty property = do
    result <- findCounterexample property
    let known = propertyName property `elem` knownFailures
    case result of
        Nothing -> do
            when known (putStrLn ("NOTE: property " ++ propertyName property ++ " is listed in knownFailures but passed"))
            pure True
        Just counterexample
            | known -> putStrLn ("KNOWN FAILURE: " ++ describeCounterexample property counterexample) >> pure True
            | otherwise -> putStrLn ("FAIL: " ++ describeCounterexample property counterexample) >> pure False

testProperties :: Context -> IO ()
testProperties preludeContext = do
    started <- getCPUTime
    outcomes <- mapM runProperty (properties preludeContext)
    finished <- getCPUTime
    let milliseconds = (finished - started) `div` 1000000000
        totalCases = sum (map propertyCases (properties preludeContext))
    putStrLn ("properties: " ++ show (length outcomes) ++ " properties, " ++ show totalCases ++ " cases, " ++ show milliseconds ++ " ms")
    unless (and outcomes) exitFailure

-- Generators

binderNames :: [Identifier]
binderNames = map Identifier ["x", "y", "z", "x1"]

freeNames :: [Identifier]
freeNames = map Identifier ["x", "y", "x1", "a", "b"]

scopedLambdaTerm :: [Identifier] -> Generator Expression
scopedLambdaTerm free = sized (build [])
  where
    build scope size
        | size <= 0 && null available = (\name -> Lambda Explicit name Nothing (Variable name)) <$> elementOf binderNames
        | size <= 0 = variable
        | otherwise =
            frequency
                [ (if null available then 0 else 2, variable)
                , (3, abstraction)
                , (3, application)
                ]
      where
        available = scope ++ free
        variable = Variable <$> elementOf available
        abstraction = do
            name <- elementOf binderNames
            Lambda Explicit name Nothing <$> build (name : scope) (size - 1)
        application = Application Explicit <$> build scope (size `div` 2) <*> build scope (size `div` 2)

-- | Syntax trees the parser produces, mixing the constructs the formatter has
-- to print back exactly: explicit, implicit and instance arguments, infix
-- operators, prefix negation, projections, record updates and escaped
-- literals.
surfaceTerm :: Generator Expression
surfaceTerm = sized build
  where
    build size
        | size <= 0 = atom
        | otherwise =
            frequency
                [ (2, atom)
                , (3, Application Explicit <$> build half <*> build half)
                , (2, Application Implicit <$> build half <*> build half)
                , (1, Application Instance <$> build half <*> build half)
                , (2, infixApplication <$> elementOf operators <*> build half <*> build half)
                , (1, negation <$> build (size - 1))
                , (2, Projection <$> build (size - 1) <*> elementOf fieldNames)
                , (2, update <$> build half <*> fields half)
                , (1, Lambda Explicit <$> elementOf binderNames <*> pure Nothing <*> build (size - 1))
                ]
      where
        half = size `div` 2
    atom =
        frequency
            [ (4, Variable <$> elementOf freeNames)
            , (1, Literal . LitInt . fromIntegral <$> chooseInt 0 99)
            , (1, Literal . LitString . Text.pack <$> (chooseInt 0 4 >>= \count -> listOfLength count (elementOf awkwardCharacters)))
            , (1, Literal . LitChar <$> elementOf awkwardCharacters)
            , (1, pure (Literal (LitFloat (floatFromNumber 1.5))))
            ]
    operators = map Identifier ["+", "-", "*", "==", "&&"]
    fieldNames = map Identifier ["px", "py", "inner"]
    awkwardCharacters = "a\"'\\\n\t\r\0\1\DEL\233 "
    infixApplication op left right = Application Explicit (Application Explicit (Variable op) left) right
    -- The parser reads @-e@ as integer negation, and as float negation of a
    -- float literal or of an infix expression starting with one.
    negation operand = Application Explicit (PrimOp (negationOperation operand)) operand
    update subject assignments = Let recordUpdateBinder Nothing subject (RecordLiteral recordUpdateBinder assignments)
    fields size = do
        count <- chooseInt 1 2
        names <- listOfLength count (elementOf fieldNames)
        values <- listOfLength count (build size)
        pure (zip (nubBy (\left right -> left == right) names) values)

closedLambdaTerm :: Generator Expression
closedLambdaTerm = scopedLambdaTerm []

openLambdaTerm :: Generator Expression
openLambdaTerm = scopedLambdaTerm freeNames

data SimpleType
    = Base
    | Arrow SimpleType SimpleType
    deriving (Eq)

type TypedScope = [(Identifier, SimpleType)]

visibleVariables :: TypedScope -> TypedScope
visibleVariables = nubBy (\left right -> fst left == fst right)

hasBaseVariable :: TypedScope -> Bool
hasBaseVariable scope = any ((== Base) . snd) (visibleVariables scope)

-- A type with a base-typed argument somewhere along its spine has a closed inhabitant.
closedInhabited :: SimpleType -> Bool
closedInhabited Base = False
closedInhabited (Arrow argument result) = argument == Base || closedInhabited result

argumentTypes :: [SimpleType]
argumentTypes =
    [ Base
    , Arrow Base Base
    , Arrow Base (Arrow Base Base)
    , Arrow (Arrow Base Base) (Arrow Base Base)
    , Arrow (Arrow Base Base) Base
    ]

closedTypes :: [SimpleType]
closedTypes = filter closedInhabited argumentTypes

-- Simply typed by construction, hence strongly normalising.
-- Requires a visible base-typed variable in scope or a closedInhabited target type.
terminatingTerm :: TypedScope -> SimpleType -> Generator Expression
terminatingTerm scope targetType = sized build
  where
    matching = [name | (name, variableType) <- visibleVariables scope, variableType == targetType]
    variable = Variable <$> elementOf matching
    build size
        | size <= 0 = leaf
        | otherwise =
            frequency
                [ (if null matching then 0 else 2, variable)
                , (if targetType == Base then 0 else 4, abstraction)
                , (4, application)
                ]
    leaf = case targetType of
        Arrow _ _ -> frequency [(if null matching then 0 else 3, variable), (1, abstraction)]
        Base -> variable
    abstraction = case targetType of
        Base -> variable
        Arrow argumentType resultType -> do
            name <- elementOf
                [ candidate
                | candidate <- binderNames
                , not (hasBaseVariable scope) || hasBaseVariable ((candidate, argumentType) : scope)
                ]
            body <- sized (\size -> resize (size - 1) (terminatingTerm ((name, argumentType) : scope) resultType))
            pure (Lambda Explicit name Nothing body)
    application = do
        argumentType <- elementOf (if hasBaseVariable scope then argumentTypes else closedTypes)
        function <- smaller (terminatingTerm scope (Arrow argumentType targetType))
        argument <- smaller (terminatingTerm scope argumentType)
        pure (Application Explicit function argument)

openScope :: TypedScope
openScope =
    [ (Identifier "x", Base)
    , (Identifier "y", Arrow Base Base)
    , (Identifier "x1", Base)
    , (Identifier "a", Base)
    , (Identifier "b", Arrow Base Base)
    ]

openTerminatingTerm :: Generator Expression
openTerminatingTerm = elementOf argumentTypes >>= terminatingTerm openScope

closedTerminatingTerm :: Generator Expression
closedTerminatingTerm = elementOf closedTypes >>= terminatingTerm []

data BetaRedex = BetaRedex
    { redexParameter :: Identifier
    , redexBody :: Expression
    , redexArgument :: Expression
    }

betaRedex :: TypedScope -> Generator BetaRedex
betaRedex argumentScope = do
    parameter <- elementOf binderNames
    parameterType <- elementOf (if hasBaseVariable argumentScope then argumentTypes else closedTypes)
    bodyType <- elementOf argumentTypes
    body <- terminatingTerm ((parameter, parameterType) : openScope) bodyType
    argument <- terminatingTerm argumentScope parameterType
    pure (BetaRedex parameter body argument)

data ArithmeticOperator
    = Plus
    | Minus
    | Times

data Comparison
    = LessThan
    | LessOrEqual
    | EqualTo

data IntegerTerm
    = IntegerLiteral Integer
    | IntegerVariable Text
    | Arithmetic ArithmeticOperator IntegerTerm IntegerTerm
    | Conditional Comparison IntegerTerm IntegerTerm IntegerTerm IntegerTerm
    | LocalBinding Text IntegerTerm IntegerTerm

integerTerm :: Generator IntegerTerm
integerTerm = sized (build [])
  where
    build scope size
        | size <= 0 = leaf
        | otherwise =
            frequency
                [ (2, leaf)
                , (5, Arithmetic <$> elementOf [Plus, Minus, Times] <*> half <*> half)
                , (2, Conditional <$> elementOf [LessThan, LessOrEqual, EqualTo] <*> third <*> third <*> third <*> third)
                , (2, localBinding)
                ]
      where
        leaf =
            frequency
                [ (3, IntegerLiteral . fromIntegral <$> chooseInt 0 9)
                , (if null scope then 0 else 2, IntegerVariable <$> elementOf scope)
                ]
        half = build scope (size `div` 2)
        third = build scope (size `div` 3)
        localBinding = do
            name <- elementOf ["m", "n", "k"]
            LocalBinding name <$> half <*> build (name : scope) (size `div` 2)

renderIntegerTerm :: Int -> IntegerTerm -> Text
renderIntegerTerm precedence term = case term of
    IntegerLiteral value -> Text.pack (show value)
    IntegerVariable name -> name
    Arithmetic Plus left right -> infixText 6 "+" left right
    Arithmetic Minus left right -> infixText 6 "-" left right
    Arithmetic Times left right -> infixText 7 "*" left right
    Conditional comparison left right whenTrue whenFalse ->
        parenthesizeWhen (precedence > 0)
            ( "if " <> renderIntegerTerm 5 left <> comparisonText comparison <> renderIntegerTerm 5 right
                <> " then " <> renderIntegerTerm 0 whenTrue
                <> " else " <> renderIntegerTerm 0 whenFalse
            )
    LocalBinding name definition body ->
        parenthesizeWhen (precedence > 0)
            ("let " <> name <> " = " <> renderIntegerTerm 0 definition <> " in " <> renderIntegerTerm 0 body)
  where
    infixText level symbol left right =
        parenthesizeWhen (precedence > level)
            (renderIntegerTerm level left <> " " <> symbol <> " " <> renderIntegerTerm (level + 1) right)
    comparisonText LessThan = " < "
    comparisonText LessOrEqual = " <= "
    comparisonText EqualTo = " == "
    parenthesizeWhen needed text = if needed then "(" <> text <> ")" else text

referenceValue :: Map.Map Text Integer -> IntegerTerm -> Integer
referenceValue bindings term = case term of
    IntegerLiteral value -> value
    IntegerVariable name -> Map.findWithDefault 0 name bindings
    Arithmetic Plus left right -> referenceValue bindings left + referenceValue bindings right
    Arithmetic Minus left right -> referenceValue bindings left - referenceValue bindings right
    Arithmetic Times left right -> referenceValue bindings left * referenceValue bindings right
    Conditional comparison left right whenTrue whenFalse ->
        if compareWith comparison (referenceValue bindings left) (referenceValue bindings right)
            then referenceValue bindings whenTrue
            else referenceValue bindings whenFalse
    LocalBinding name definition body ->
        referenceValue (Map.insert name (referenceValue bindings definition) bindings) body
  where
    compareWith LessThan = (<)
    compareWith LessOrEqual = (<=)
    compareWith EqualTo = (==)

sourceAndValue :: IntegerTerm -> (Text, Integer)
sourceAndValue term = (renderIntegerTerm 0 term, referenceValue Map.empty term)

wellTypedIntExpression :: Generator (Text, Integer)
wellTypedIntExpression = sourceAndValue <$> integerTerm

conditionalsOnlyInTailPosition :: IntegerTerm -> Bool
conditionalsOnlyInTailPosition = tailPosition
  where
    tailPosition term = case term of
        Conditional _ left right whenTrue whenFalse -> operand left && operand right && tailPosition whenTrue && tailPosition whenFalse
        LocalBinding _ definition body -> tailPosition definition && tailPosition body
        _ -> operand term
    operand term = case term of
        Conditional _ _ _ _ _ -> False
        Arithmetic _ left right -> operand left && operand right
        LocalBinding _ definition body -> tailPosition definition && tailPosition body
        _ -> True

intExpressionWithTailConditionals :: Generator (Text, Integer)
intExpressionWithTailConditionals = do
    term <- integerTerm
    if conditionalsOnlyInTailPosition term
        then pure (sourceAndValue term)
        else smaller intExpressionWithTailConditionals

natural :: Generator Expression
natural = tower <$> chooseInt 0 6
  where
    tower :: Int -> Expression
    tower count = iterate (Application Explicit (Variable (Identifier "Succ"))) (Variable (Identifier "Zero")) !! count

naturalSource :: Generator Text
naturalSource = (\tower -> "(" <> prettyExpression tower <> ")") <$> natural

intListSource :: Generator Text
intListSource = do
    count <- chooseInt 0 6
    elements <- listOfLength count (chooseInt 0 20)
    pure ("([" <> Text.intercalate ", " (map (Text.pack . show) elements) <> "] :: List Int)")

-- Helpers

-- Where-bound statements are left untouched: none of the generators produce them.
stripLocations :: Expression -> Expression
stripLocations expression = case expression of
    Located _ inner -> stripLocations inner
    Lambda visibility parameter parameterType body -> Lambda visibility parameter (fmap stripLocations parameterType) (stripLocations body)
    Application visibility function argument -> Application visibility (stripLocations function) (stripLocations argument)
    Pi visibility parameter domain codomain -> Pi visibility parameter (stripLocations domain) (stripLocations codomain)
    Let name definitionType definition body -> Let name (fmap stripLocations definitionType) (stripLocations definition) (stripLocations body)
    Case target motive branches -> Case (stripLocations target) (fmap (fmap stripLocations) motive) (map stripBranch branches)
    Annotation term annotationType -> Annotation (stripLocations term) (stripLocations annotationType)
    ByRun inner -> ByRun (stripLocations inner)
    Projection term field -> Projection (stripLocations term) field
    RecordLiteral name fields -> RecordLiteral name [(field, stripLocations value) | (field, value) <- fields]
    Tuple elements -> Tuple (map stripLocations elements)
    Variable _ -> expression
    Universe _ -> expression
    Literal _ -> expression
    PrimType _ -> expression
    PrimOp _ -> expression
    Identity -> expression
    Reflexivity -> expression
    J -> expression
    Quotient _ -> expression
    Axiom _ -> expression
    Access _ -> expression
    VoidType -> expression
    Abort -> expression
    Hole _ -> expression
    MetaVar _ -> expression
  where
    stripBranch (CaseBranch branchPatternValue rightHandSides whereStatements) =
        CaseBranch branchPatternValue (map stripRightHandSide rightHandSides) whereStatements
    stripRightHandSide (GuardedRhs guards body) = GuardedRhs (map stripGuard guards) (stripLocations body)
    stripGuard (BoolGuard condition) = BoolGuard (stripLocations condition)
    stripGuard (PatGuard guardPattern scrutinee) = PatGuard guardPattern (stripLocations scrutinee)

-- Renames every binder to a name outside every generator's name pool.
renameBinders :: Expression -> Expression
renameBinders expression = evalState (rename Map.empty expression) (0 :: Int)
  where
    rename :: Map.Map Identifier Identifier -> Expression -> State Int Expression
    rename renaming term = case term of
        Variable name -> pure (Variable (Map.findWithDefault name name renaming))
        Lambda visibility parameter parameterType body -> do
            fresh <- state (\counter -> (Identifier ("renamed" <> Text.pack (show counter)), counter + 1))
            Lambda visibility fresh parameterType <$> rename (Map.insert parameter fresh renaming) body
        Application visibility function argument ->
            Application visibility <$> rename renaming function <*> rename renaming argument
        _ -> pure term

normalForm :: Expression -> Expression
normalForm = normalize emptyEnvironment

definitionallyEqual :: Expression -> Expression -> Bool
definitionallyEqual = areDefinitionallyEqual emptyEnvironment

-- | An expression as `ambiguos format` prints it.
formatted :: Expression -> Text
formatted = prettyExpressionWith (formatterConfig defaultFixityEnv [])

pretty :: Expression -> String
pretty = Text.unpack . prettyExpression

evaluateSource :: Context -> Text -> Either String Value
evaluateSource context source = case parseExpression source of
    Left parseError -> Left ("parse error in " ++ Text.unpack source ++ ": " ++ show parseError)
    Right expression -> case synthesize context expression of
        Left typeError -> Left ("type error in " ++ Text.unpack source ++ ": " ++ show typeError)
        Right (elaborated, _, _) -> Right (evaluate (contextRuntimeEnv context) elaborated)

sameValue :: Context -> Text -> Text -> Maybe String
sameValue context left right = case (evaluateSource context left, evaluateSource context right) of
    (Left failure, _) -> Just failure
    (_, Left failure) -> Just failure
    (Right leftValue, Right rightValue) ->
        holds
            (Text.unpack left ++ " evaluated to " ++ show leftValue ++ " but " ++ Text.unpack right ++ " evaluated to " ++ show rightValue)
            (leftValue == rightValue)

roundTrips :: Expression -> Maybe String
roundTrips expression = case parseExpression (prettyExpression expression) of
    Left parseError -> Just ("printed form " ++ pretty expression ++ " does not parse: " ++ show parseError)
    Right reparsed ->
        holds
            ("printed form " ++ pretty expression ++ " parses back as " ++ pretty (stripLocations reparsed))
            (alphaEquivalent (stripLocations reparsed) (stripLocations expression))

sourceRoundTrips :: (Expression -> Expression) -> Text -> Maybe String
sourceRoundTrips prepare source = case parseExpression source of
    Left parseError -> Just ("source does not parse: " ++ show parseError)
    Right expression -> roundTrips (prepare expression)

-- Properties

properties :: Context -> [Property]
properties preludeContext =
    [ Property "normalisation is idempotent" 101 300 12 $
        forAll openTerminatingTerm pretty $ \term ->
            holds
                ("normal form " ++ pretty (normalForm term) ++ " renormalises to " ++ pretty (normalForm (normalForm term)))
                (alphaEquivalent (normalForm (normalForm term)) (normalForm term))
    , Property "normalisation respects alpha-equivalence" 102 300 12 $
        forAll openTerminatingTerm pretty $ \term ->
            let renamed = renameBinders term
             in firstFailure
                    [ holds ("renamed term " ++ pretty renamed ++ " is not alpha-equivalent") (alphaEquivalent term renamed)
                    , holds ("renamed term " ++ pretty renamed ++ " is not alpha-equivalent (flipped)") (alphaEquivalent renamed term)
                    , holds ("renamed term " ++ pretty renamed ++ " is not definitionally equal") (definitionallyEqual term renamed)
                    , holds
                        ("normal forms differ: " ++ pretty (normalForm term) ++ " versus " ++ pretty (normalForm renamed))
                        (alphaEquivalent (normalForm term) (normalForm renamed))
                    ]
    , Property "alpha-equivalence of untyped terms survives renaming" 103 300 10 $
        forAll openLambdaTerm pretty $ \term ->
            holds ("renamed term " ++ pretty (renameBinders term) ++ " is not alpha-equivalent") (alphaEquivalent term (renameBinders term))
    , Property "substitution is capture-avoiding" 104 400 10 $
        forAll substitutionCase renderSubstitutionCase $ \(variable, replacement, term) ->
            let result = substitute variable replacement term
                allowed = Set.union (Set.delete variable (freeVariables term)) (freeVariables replacement)
                expectedFree =
                    if Set.member variable (freeVariables term)
                        then allowed
                        else freeVariables term
             in firstFailure
                    [ holds
                        ("result " ++ pretty result ++ " has free variables " ++ show (Set.toList (freeVariables result)) ++ ", allowed " ++ show (Set.toList allowed))
                        (Set.isSubsetOf (freeVariables result) allowed)
                    , holds
                        ("result " ++ pretty result ++ " has free variables " ++ show (Set.toList (freeVariables result)) ++ ", expected exactly " ++ show (Set.toList expectedFree))
                        (freeVariables result == expectedFree)
                    , holds
                        ("variable is not free in the term, yet the result is " ++ pretty result)
                        (Set.member variable (freeVariables term) || alphaEquivalent result term)
                    ]
    , Property "substitution commutes with alpha-renaming" 105 400 10 $
        forAll substitutionCase renderSubstitutionCase $ \(variable, replacement, term) ->
            let direct = substitute variable replacement term
                viaRenamed = substitute variable replacement (renameBinders term)
             in holds
                    ("direct result " ++ pretty direct ++ " versus result on renamed term " ++ pretty viaRenamed)
                    (alphaEquivalent direct viaRenamed)
    , Property "beta reduction agrees with substitution (closed argument)" 106 300 10 $
        forAll (betaRedex []) renderBetaRedex betaSound
    , Property "beta reduction agrees with substitution (open argument)" 107 300 10 $
        forAll (betaRedex openScope) renderBetaRedex betaSound
    , Property "definitional equality is reflexive and symmetric" 108 300 12 $
        forAll ((,) <$> openTerminatingTerm <*> openTerminatingTerm) (\(left, right) -> pretty left ++ " and " ++ pretty right) $ \(left, right) ->
            firstFailure
                [ holds "term is not equal to itself" (definitionallyEqual left left)
                , holds "equality is not symmetric" (definitionallyEqual left right == definitionallyEqual right left)
                , holds "renamed term is not equal to the term" (definitionallyEqual (renameBinders left) left)
                ]
    , Property "a term is definitionally equal to its normal form" 109 300 12 $
        forAll openTerminatingTerm pretty $ \term ->
            firstFailure
                [ holds ("not equal to normal form " ++ pretty (normalForm term)) (definitionallyEqual term (normalForm term))
                , holds ("normal form " ++ pretty (normalForm term) ++ " not equal to the term") (definitionallyEqual (normalForm term) term)
                ]
    , Property "closed terminating terms normalise to closed terms" 110 300 12 $
        forAll closedTerminatingTerm pretty $ \term ->
            holds
                ("normal form " ++ pretty (normalForm term) ++ " has free variables")
                (Set.null (freeVariables term) && Set.null (freeVariables (normalForm term)))
    , Property "parse/pretty round trip of closed lambda terms" 111 300 10 $
        forAll closedLambdaTerm pretty roundTrips
    , Property "parse/pretty round trip of open lambda terms" 112 300 10 $
        forAll openLambdaTerm pretty roundTrips
    , Property "parse/pretty round trip of location-free Int expressions with conditionals in tail position" 113 300 14 $
        forAll intExpressionWithTailConditionals (Text.unpack . fst) (sourceRoundTrips stripLocations . fst)
    , Property "parse/pretty round trip of location-free Int expressions" 120 300 14 $
        forAll wellTypedIntExpression (Text.unpack . fst) (sourceRoundTrips stripLocations . fst)
    , Property "the formatter prints surface syntax trees back exactly" 122 400 12 $
        forAll surfaceTerm (Text.unpack . formatted) $ \term ->
            case parseExpression (formatted term) of
                Left parseError -> Just ("formatted form does not parse: " ++ show parseError)
                Right reparsed ->
                    holds
                        ("formatted form parses back as " ++ show (stripLocations reparsed) ++ " instead of " ++ show term)
                        (stripLocations reparsed == term)
    , Property "parse/pretty round trip of parsed Int expressions with conditionals in tail position" 121 300 14 $
        forAll intExpressionWithTailConditionals (Text.unpack . fst) (sourceRoundTrips id . fst)
    , Property "evaluation agrees with the reference interpreter" 114 300 14 $
        forAll wellTypedIntExpression (Text.unpack . fst) $ \(source, expected) ->
            case evaluateSource preludeContext source of
                Left failure -> Just failure
                Right actual ->
                    holds
                        ("expected " ++ show expected ++ ", evaluated to " ++ show actual)
                        (actual == VLit (LitInt expected))
    , Property "types are preserved under normalisation" 115 200 14 $
        forAll wellTypedIntExpression (Text.unpack . fst) $ \(source, expected) ->
            typePreserved preludeContext source expected
    , Property "addition is commutative on small naturals" 116 200 0 $
        forAll ((,) <$> naturalSource <*> naturalSource) (\(left, right) -> Text.unpack (left <> " and " <> right)) $ \(left, right) ->
            sameValue preludeContext ("addition " <> left <> " " <> right) ("addition " <> right <> " " <> left)
    , Property "addition is associative on small naturals" 117 200 0 $
        forAll ((,,) <$> naturalSource <*> naturalSource <*> naturalSource) (\(first, second, third) -> Text.unpack (Text.unwords [first, second, third])) $ \(first, second, third) ->
            sameValue preludeContext
                ("addition (addition " <> first <> " " <> second <> ") " <> third)
                ("addition " <> first <> " (addition " <> second <> " " <> third <> ")")
    , Property "length distributes over append" 118 200 0 $
        forAll ((,) <$> intListSource <*> intListSource) (\(left, right) -> Text.unpack (left <> " and " <> right)) $ \(left, right) ->
            sameValue preludeContext
                ("length (append " <> left <> " " <> right <> ")")
                ("length " <> left <> " + length " <> right)
    , Property "reverse is an involution" 119 200 0 $
        forAll intListSource Text.unpack $ \list ->
            sameValue preludeContext ("reverse (reverse " <> list <> ")") list
    ]
  where
    substitutionCase = (,,) <$> elementOf freeNames <*> smaller openLambdaTerm <*> openLambdaTerm
    renderSubstitutionCase (variable, replacement, term) =
        "[" ++ pretty (Variable variable) ++ " := " ++ pretty replacement ++ "] " ++ pretty term
    renderBetaRedex redex =
        pretty (Application Explicit (Lambda Explicit (redexParameter redex) Nothing (redexBody redex)) (redexArgument redex))
    betaSound redex =
        let applied = normalForm (Application Explicit (Lambda Explicit (redexParameter redex) Nothing (redexBody redex)) (redexArgument redex))
            substituted = normalForm (substitute (redexParameter redex) (redexArgument redex) (redexBody redex))
         in holds
                ("application normalises to " ++ pretty applied ++ " but the substituted body normalises to " ++ pretty substituted)
                (alphaEquivalent applied substituted)

typePreserved :: Context -> Text -> Integer -> Maybe String
typePreserved context source expected = case parseExpression source of
    Left parseError -> Just ("source does not parse: " ++ show parseError)
    Right expression -> case synthesize context expression of
        Left typeError -> Just ("type error: " ++ show typeError)
        Right (elaborated, inferredType, goals) ->
            let normalised = normalize (contextRuntimeEnv context) elaborated
             in case synthesize context normalised of
                    Left typeError -> Just ("normal form " ++ pretty normalised ++ " does not type-check: " ++ show typeError)
                    Right (_, normalisedType, _) ->
                        firstFailure
                            [ holds ("inference left " ++ show (length goals) ++ " goals") (null goals)
                            , holds ("inferred type is " ++ pretty inferredType) (stripLocations inferredType == PrimType PTInt)
                            , holds
                                ("normal form " ++ pretty normalised ++ " has type " ++ pretty normalisedType ++ ", the expression has type " ++ pretty inferredType)
                                (alphaEquivalent inferredType normalisedType)
                            , holds
                                ("normal form is " ++ pretty normalised ++ ", expected the literal " ++ show expected)
                                (stripLocations normalised == Literal (LitInt expected))
                            ]
