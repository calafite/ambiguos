{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-25

{- | every reader of a closed term finds the same value.

the kernel computes a term while it compares types, the core does so again on its own, and a run does it
a third time and leaves a fact that the core believes. a value that two of them do not share is a false
equation. the terms here are random and closed, over the numbers, truth values, characters, texts, natural
numbers and optional characters that all of them compute, with values at the edges of each type. the
expected value comes from the small semantics of this module, which shares no code with the checkers.
-}
module ReaderAgreementTests (
    testReaderAgreement,
    Kind (..),
    Term,
    Value (..),
    Agreement (..),
    agreement,
    tally,
    closedTerm,
    eagerMeaning,
    kinds,
    otherValue,
    termSource,
    typeSource,
    valueSource,
) where

import AST (Expression (..), Identifier (..), Literal (..), Visibility (..))
import Control.Monad (foldM, guard, join)
import Core.Check (convertible)
import Core.Lower (lowerCheckedContext, lowerCheckedTermWithType)
import Core.Syntax (GlobalEnv)
import Data.Char (chr, ord)
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import qualified Data.Text as Text
import Evaluation (areDefinitionallyEqual, normalize)
import Evaluation.Strict (StrictValue (..), evalStrictClosed)
import GHC.Num.Integer (integerLog2)
import Generator (Generator, Seed (..), chooseInt, elementOf, frequency, runGenerator, sized, smaller)
import Numeric (showHex)
import Parser (parseExpression)
import ProbeSupport (constructorNames)
import Support (assert, orFail)
import TypeChecker (Context (..), synthesize)

-- | the types of the terms.
data Kind = Number | Truth | Letter | Words | Natural | Optional
    deriving (Bounded, Enum, Eq, Show)

-- | every type.
kinds :: [Kind]
kinds = [minBound .. maxBound]

-- | the values of the types.
data Value
    = NumberValue !Integer
    | TruthValue !Bool
    | LetterValue !Char
    | WordsValue !String
    | NaturalValue !Int
    | OptionalValue !(Maybe Char)
    deriving (Eq, Show)

-- | an operation: how it is written, the types of its arguments and of its result, and its value on known arguments.
data Operator = Operator
    { operatorSource :: !([Text] -> Text)
    , operatorArguments :: ![Kind]
    , operatorResult :: !Kind
    , operatorMeaning :: !([Value] -> Maybe Value)
    }

{- | a closed or open term. a match is written over its target, or in a function that is applied to the target:
the core reads the second form also where no type is written for the result of the target.
-}
data Term
    = Known !Value
    | Named !Text
    | Operation !Operator ![Term]
    | Match !Bool !Kind !Term ![Row]
    | Local !Text !Kind !Term !Term
    | Repeated !Kind !Term !Term !Text !Text !Term

-- | a branch of a match with an optional guard.
data Row = Row !Pattern !(Maybe Term) !Term

-- | a pattern.
data Pattern
    = Anything
    | Bound !Text
    | Both !Text !Pattern
    | Exactly !Value
    | Built !Text ![Pattern]

-- | variables with what is known of them.
type Scope value = Map.Map Text value

-- * the reference semantics

{- | the value of a term when a part that is not needed may be without one.
a value that is not there means that the term waits, or that it is too large for this test to compute.
-}
lazyMeaning :: Scope (Maybe Value) -> Term -> Maybe Value
lazyMeaning = meaningWith (const id)

-- | the value of a closed term when every part has one, as a run that computes each argument first finds it.
eagerMeaning :: Term -> Maybe Value
eagerMeaning = meaningWith (\needed rest -> needed >> rest) Map.empty

-- | the value of a term, given what a part that may be unused contributes.
meaningWith :: (Maybe Value -> Maybe Value -> Maybe Value) -> Scope (Maybe Value) -> Term -> Maybe Value
meaningWith demand = go
  where
    go scope term = case term of
        Known value -> Just value
        Named name -> join (Map.lookup name scope)
        Operation operator arguments -> traverse (go scope) arguments >>= operatorMeaning operator
        Match _ _ target rows -> let value = go scope target in demand value (firstFit scope value rows)
        Local name _ definition body -> let value = go scope definition in demand value (go (Map.insert name value scope) body)
        Repeated _ count start index accumulator step -> do
            NumberValue rounds <- go scope count
            let once current number =
                    let next = go (Map.insert accumulator current (Map.insert index (Just (NumberValue number)) scope)) step
                     in demand current (Just (NumberValue 0)) >> Just next
            foldM once (go scope start) [0 .. rounds - 1] >>= id
    firstFit _ _ [] = Nothing
    firstFit scope value (Row pattern condition body : rows) = do
        fitted <- fit pattern value
        case fitted of
            Nothing -> firstFit scope value rows
            Just bound -> do
                let inner = Map.union bound scope
                accepted <- maybe (Just (TruthValue True)) (go inner) condition
                if accepted == TruthValue True then go inner body else firstFit scope value rows

{- | the variables that a pattern binds when it fits a value, or an inner nothing when it does not fit.
an outer nothing means that the value is not known and the pattern asks about it.
-}
fit :: Pattern -> Maybe Value -> Maybe (Maybe (Scope (Maybe Value)))
fit pattern value = case pattern of
    Anything -> Just (Just Map.empty)
    Bound name -> Just (Just (Map.singleton name value))
    Both name inner -> fmap (Map.insert name value) <$> fit inner value
    Exactly expected -> (\known -> Map.empty <$ guard (known == expected)) <$> value
    Built constructor fields -> do
        (actual, parts) <- takenApart <$> value
        if actual /= constructor
            then Just Nothing
            else fmap Map.unions . sequence <$> traverse (uncurry fit) (zip fields (map Just parts))

-- | the constructor of a value with its fields.
takenApart :: Value -> (Text, [Value])
takenApart value = case value of
    TruthValue truth -> (if truth then "True" else "False", [])
    WordsValue [] -> ("[]", [])
    WordsValue (first : rest) -> (":", [LetterValue first, WordsValue rest])
    NaturalValue 0 -> ("Zero", [])
    NaturalValue count -> ("Succ", [NaturalValue (count - 1)])
    OptionalValue found -> maybe ("Nothing", []) (\letter -> ("Just", [LetterValue letter])) found
    NumberValue _ -> ("", [])
    LetterValue _ -> ("", [])

-- * the operations

-- | every operation that the readers compute, written as a call and, where there is one, with an operator.
operators :: [Operator]
operators =
    numberPairs ++ comparisons
        ++ [ call "primIntNeg" [Number] Number (\arguments -> case arguments of [NumberValue a] -> Just (NumberValue (negate a)); _ -> Nothing)
           , Operator (\arguments -> "(- " <> Text.concat arguments <> ")") [Number] Number (\arguments -> case arguments of [NumberValue a] -> Just (NumberValue (0 - a)); _ -> Nothing)
           , call "primIntToChar" [Number] Letter (\arguments -> case arguments of [NumberValue a] | (a >= 0 && a < 0xD800) || (a > 0xDFFF && a < 0x110000) -> Just (LetterValue (chr (fromInteger a))); _ -> Nothing)
           , call "primCharToInt" [Letter] Number (\arguments -> case arguments of [LetterValue a] -> Just (NumberValue (toInteger (ord a))); _ -> Nothing)
           , call "primIntToString" [Number] Words (\arguments -> case arguments of [NumberValue a] -> Just (WordsValue (show a)); _ -> Nothing)
           , call "primCharToString" [Letter] Words (\arguments -> case arguments of [LetterValue a] -> Just (WordsValue [a]); _ -> Nothing)
           , call "primNatToInt" [Natural] Number (\arguments -> case arguments of [NaturalValue a] -> Just (NumberValue (toInteger a)); _ -> Nothing)
           , call "primStringLength" [Words] Number (\arguments -> case arguments of [WordsValue a] -> Just (NumberValue (toInteger (length a))); _ -> Nothing)
           , call "primStringToList" [Words] Words onlyArgument
           , call "primListToString" [Words] Words onlyArgument
           , call "primStringIndex" [Words, Number] Optional (\arguments -> case arguments of [WordsValue a, NumberValue b] -> Just (OptionalValue (lookup b (zip [0 ..] a))); _ -> Nothing)
           , call "primStringSlice" [Words, Number] Words (\arguments -> case arguments of [WordsValue a, NumberValue b] -> Just (WordsValue [letter | (place, letter) <- zip [0 ..] a, place >= b]); _ -> Nothing)
           , call "Succ" [Natural] Natural (\arguments -> case arguments of [NaturalValue a] -> Just (NaturalValue (a + 1)); _ -> Nothing)
           , call "Just" [Letter] Optional (\arguments -> case arguments of [LetterValue a] -> Just (OptionalValue (Just a)); _ -> Nothing)
           , call "not" [Truth] Truth (\arguments -> case arguments of [TruthValue a] -> Just (TruthValue (not a)); _ -> Nothing)
           , call "addition" [Natural, Natural] Natural (\arguments -> case arguments of [NaturalValue a, NaturalValue b] -> Just (NaturalValue (a + b)); _ -> Nothing)
           , infixed ":" [Letter, Words] Words (\arguments -> case arguments of [LetterValue a, WordsValue b] -> Just (WordsValue (a : b)); _ -> Nothing)
           ]
        ++ [written [Words, Words] Words (\arguments -> case arguments of [WordsValue a, WordsValue b] -> Just (WordsValue (a ++ b)); _ -> Nothing) | written <- [call "primStringAppend", infixed "++"]]
        ++ [written [kind, kind] Truth sameArguments | (kind, written) <- [(Truth, call "primBoolEq"), (Truth, infixed "=="), (Letter, call "primCharEq"), (Letter, infixed "=="), (Words, call "primStringEq"), (Words, infixed "==")]]
        ++ [infixed "/=" [kind, kind] Truth (\arguments -> do TruthValue same <- sameArguments arguments; Just (TruthValue (not same))) | kind <- [Number, Truth, Letter, Words]]
  where
    onlyArgument arguments = case arguments of
        [value] -> Just value
        _ -> Nothing
    sameArguments arguments = case arguments of
        [left, right] -> Just (TruthValue (left == right))
        _ -> Nothing
    comparisons =
        [ written [Number, Number] Truth (\arguments -> case arguments of [NumberValue a, NumberValue b] -> Just (TruthValue (compared a b)); _ -> Nothing)
        | (names, compared) <- [(("primIntEq", "=="), (==)), (("primIntNeq", "/="), (/=)), (("primIntLt", "<"), (<)), (("primIntLe", "<="), (<=)), (("primIntGt", ">"), (>)), (("primIntGe", ">="), (>=))]
        , written <- [call (fst names), infixed (snd names)]
        ]
    numberPairs =
        [ written [Number, Number] Number (\arguments -> case arguments of [NumberValue a, NumberValue b] -> NumberValue <$> computed a b; _ -> Nothing)
        | (names, computed) <-
            [ (("primIntAdd", "+"), \a b -> Just (a + b))
            , (("primIntSub", "-"), \a b -> Just (a - b))
            , (("primIntMul", "*"), \a b -> if digits a + digits b > largest then Nothing else Just (a * b))
            , (("primIntDiv", "/"), \a b -> if b == 0 then Nothing else Just (fst (roundedDown a b)))
            , (("primIntMod", "%"), \a b -> if b == 0 then Nothing else Just (snd (roundedDown a b)))
            , (("primIntPow", "^"), \a b -> if b < 0 || (abs a > 1 && digits a * b > largest) then Nothing else Just (power a b))
            ]
        , written <- [call (fst names), infixed (snd names)]
        ]
    digits number = if number == 0 then 0 else toInteger (integerLog2 (abs number)) + 1
    largest = 60000

-- | an operation that is written as a call of a function.
call :: Text -> [Kind] -> Kind -> ([Value] -> Maybe Value) -> Operator
call name = Operator (\arguments -> "(" <> Text.unwords (name : arguments) <> ")")

-- | an operation that is written between its two arguments.
infixed :: Text -> [Kind] -> Kind -> ([Value] -> Maybe Value) -> Operator
infixed name = Operator (\arguments -> "(" <> Text.intercalate (" " <> name <> " ") arguments <> ")")

-- | the quotient and the rest of a division that rounds toward minus infinity, from one that rounds toward zero.
roundedDown :: Integer -> Integer -> (Integer, Integer)
roundedDown a b =
    let (quotient, rest) = a `quotRem` b
     in if rest /= 0 && signum rest /= signum b then (quotient - 1, rest + b) else (quotient, rest)

-- | a power by squares, where a base of zero or one never needs the size of the exponent.
power :: Integer -> Integer -> Integer
power base count
    | count == 0 = 1
    | base == 0 || base == 1 = base
    | base == -1 = if even count then 1 else -1
    | otherwise = let half = power base (count `div` 2) in half * half * (if odd count then base else 1)

-- * random terms

-- | a random closed term of a type.
closedTerm :: Kind -> Generator Term
closedTerm = termOf Map.empty

-- | a random term of a type over some variables. the names are few, so that they often hide each other.
termOf :: Scope Kind -> Kind -> Generator Term
termOf scope kind = sized build
  where
    build size
        | size <= 1 = leaf
        | otherwise = frequency [(1, leaf), (6, smaller operation), (3, smaller match), (1, smaller local), (if kind == Natural then 0 else 1, smaller repeated)]
    leaf = frequency ((2, Known <$> knownValue kind) : [(3, Named <$> elementOf names) | names@(_ : _) <- [[name | (name, known) <- Map.toList scope, known == kind]]])
    operation = do
        operator <- elementOf [candidate | candidate <- operators, operatorResult candidate == kind]
        Operation operator <$> traverse (termOf scope) (operatorArguments operator)
    match = do
        matched <- elementOf kinds
        target <- termOf scope matched
        count <- chooseInt 1 3
        rows <- traverse (const (row matched)) [1 .. count]
        rest <- Row Anything Nothing <$> termOf scope kind
        place <- frequency [(6, pure count), (1, chooseInt 0 count)]
        through <- elementOf [True, True, False]
        pure (Match through matched target (take place rows ++ [rest] ++ drop place rows))
    row matched = do
        (pattern, bound) <- patternOf variableNames matched 3
        let inner = Map.union (Map.fromList bound) scope
        guarded <- chooseInt 0 3
        condition <- if guarded == 0 then Just <$> termOf inner Truth else pure Nothing
        Row pattern condition <$> termOf inner kind
    local = do
        bound <- elementOf kinds
        name <- elementOf variableNames
        Local name bound <$> termOf scope bound <*> termOf (Map.insert name bound scope) kind
    repeated = do
        count <- frequency [(4, Known . NumberValue . toInteger <$> chooseInt (-2) 4), (1, smaller (termOf Map.empty Truth) >>= \truth -> pure (Match False Truth truth [Row (Built "True" []) Nothing (Known (NumberValue 2)), Row Anything Nothing (Known (NumberValue 3))]))]
        index <- elementOf variableNames
        accumulator <- elementOf (filter (/= index) variableNames)
        start <- termOf scope kind
        Repeated kind count start index accumulator <$> smaller (termOf (Map.insert accumulator kind (Map.insert index Number scope)) kind)

-- | the names of the variables.
variableNames :: [Text]
variableNames = ["x", "y", "n", "a", "b"]

-- | a random pattern of a type with the variables that it binds, from the names that are left.
patternOf :: [Text] -> Kind -> Int -> Generator (Pattern, [(Text, Kind)])
patternOf free kind depth = do
    choice <- chooseInt 0 9
    case free of
        name : rest
            | choice <= 1 -> pure (Bound name, [(name, kind)])
            | choice == 2, depth > 0 -> (\(inner, bound) -> (Both name inner, (name, kind) : bound)) <$> patternOf rest kind (depth - 1)
        _
            | choice == 3 || depth <= 0 -> pure (Anything, [])
            | otherwise -> shaped
  where
    shaped = case kind of
        Number -> (\number -> (Exactly (NumberValue number), [])) <$> elementOf (filter (>= 0) edgeNumbers)
        Letter -> (\letter -> (Exactly (LetterValue letter), [])) <$> elementOf edgeLetters
        Truth -> (\name -> (Built name [], [])) <$> elementOf ["True", "False"]
        Natural -> elementOf [("Zero", []), ("Succ", [Natural])] >>= built
        Optional -> elementOf [("Nothing", []), ("Just", [Letter])] >>= built
        Words -> do
            exact <- chooseInt 0 2
            if exact == 0 then (\text -> (Exactly (WordsValue text), [])) <$> elementOf edgeWords else elementOf [("[]", []), (":", [Letter, Words]), (":", [Letter, Words])] >>= built
    built (name, fields) = do
        (patterns, bound, _) <- foldM field ([], [], free) fields
        pure (Built name patterns, bound)
    field (patterns, bound, names) fieldKind = do
        (pattern, more) <- patternOf names fieldKind (depth - 1)
        pure (patterns ++ [pattern], bound ++ more, filter (`notElem` map fst more) names)

-- | a value at the edge of a type, or a small one.
knownValue :: Kind -> Generator Value
knownValue kind = case kind of
    Number -> NumberValue <$> elementOf edgeNumbers
    Truth -> TruthValue <$> elementOf [True, False]
    Letter -> LetterValue <$> elementOf edgeLetters
    Words -> WordsValue <$> elementOf edgeWords
    Natural -> NaturalValue <$> chooseInt 0 4
    Optional -> OptionalValue <$> elementOf (Nothing : map Just edgeLetters)

-- | numbers around zero, around the sizes of a machine word and around the ends of the code points.
edgeNumbers :: [Integer]
edgeNumbers =
    [0, 1, -1, 2, 3, -3, 7, 10, 97]
        ++ [2 ^ (31 :: Int), -(2 ^ (31 :: Int)), 2 ^ (61 :: Int), 2 ^ (62 :: Int) - 1, 2 ^ (63 :: Int) - 1, 2 ^ (63 :: Int), -(2 ^ (63 :: Int)), -(2 ^ (63 :: Int)) - 1, 2 ^ (64 :: Int), 2 ^ (64 :: Int) + 1, -(2 ^ (64 :: Int)), 10 ^ (30 :: Int)]
        ++ [0xD7FF, 0xD800, 0xDFFF, 0xE000, 0xFFFF, 0x10000, 0x10FFFF, 0x110000]

-- | the first and the last character, those beside the surrogates, and ones of each length in utf-8.
edgeLetters :: String
edgeLetters = "ab\0\n\"\\\DEL\233\769\55295\57344\65533\65535\65536\128512\1114111"

-- | the empty text, texts with a zero character, and texts whose characters have several bytes or join in print.
edgeWords :: [String]
edgeWords = ["", "a", "ab", "aba", "\0", "a\0b", "\233", "e\769", "\128512", "\128512a\1114111", "\65533", "\n\"\\", "-1", "0"]

-- * source text

-- | the type in source text.
typeSource :: Kind -> Text
typeSource kind = case kind of
    Number -> "Int"
    Truth -> "Bool"
    Letter -> "Char"
    Words -> "(List Char)"
    Natural -> "Nat"
    Optional -> "(Maybe Char)"

-- | a value in source text.
valueSource :: Value -> Text
valueSource value = case value of
    NumberValue number
        | number < 0 -> "(primIntSub 0 " <> Text.pack (show (negate number)) <> ")"
        | otherwise -> Text.pack (show number)
    TruthValue truth -> if truth then "True" else "False"
    LetterValue letter -> "'" <> letterSource letter <> "'"
    WordsValue text -> "\"" <> Text.concat (map letterSource text) <> "\""
    NaturalValue 0 -> "Zero"
    NaturalValue count -> "(Succ " <> valueSource (NaturalValue (count - 1)) <> ")"
    OptionalValue found -> maybe "Nothing" (\letter -> "(Just '" <> letterSource letter <> "')") found

-- | a character in a literal, with an escape where it could be misread, and as itself where there is no escape for it.
letterSource :: Char -> Text
letterSource letter
    | letter `elem` ("\"\\'" :: String) = Text.pack ['\\', letter]
    | letter == '\0' = "\\0"
    | letter == '\n' = "\\n"
    | code < 0x20 || code == 0x7F = "\\x" <> padded 2
    | code > 0xFF && code < 0x10000 = "\\u" <> padded 4
    | otherwise = Text.singleton letter
  where
    code = ord letter
    padded count = Text.justifyRight count '0' (Text.pack (showHex code ""))

-- | a term in source text.
termSource :: Term -> Text
termSource term = case term of
    Known value -> valueSource value
    Named name -> name
    Operation operator arguments -> operatorSource operator (map termSource arguments)
    Match through kind target rows
        | through -> "((\\(target :: " <> typeSource kind <> ") -> " <> matched "target" rows <> ") " <> termSource target <> ")"
        | otherwise -> matched ("(" <> termSource target <> " :: " <> typeSource kind <> ")") rows
    Local name kind definition body -> "((\\(" <> name <> " :: " <> typeSource kind <> ") -> " <> termSource body <> ") " <> termSource definition <> ")"
    Repeated kind count start index accumulator step ->
        "(primIntFold {" <> typeSource kind <> "} " <> Text.unwords [termSource count, termSource start] <> " (\\(" <> index <> " :: Int) (" <> accumulator <> " :: " <> typeSource kind <> ") -> " <> termSource step <> "))"
  where
    matched target rows = "(case " <> target <> " of { " <> Text.intercalate "; " (map rowSource rows) <> " })"
    rowSource (Row pattern condition body) = patternSource pattern <> maybe "" ((" | " <>) . termSource) condition <> " -> " <> termSource body

-- | a pattern in source text.
patternSource :: Pattern -> Text
patternSource pattern = case pattern of
    Anything -> "_"
    Bound name -> name
    Both name inner -> "(" <> name <> "@" <> patternSource inner <> ")"
    Exactly value -> valueSource value
    Built ":" [first, rest] -> "(" <> patternSource first <> " : " <> patternSource rest <> ")"
    Built name [] -> name
    Built name fields -> "(" <> Text.unwords (name : map patternSource fields) <> ")"

-- * the comparison

-- | what the readers made of a term.
data Agreement = Agreement
    { agreementComplaints :: ![String]
    , agreementKnown :: !Bool
    -- ^ the semantics here has a value for the term
    , agreementLimit :: !(Maybe String)
    -- ^ why the core could not read the term, when it could not
    , agreementRan :: !Bool
    -- ^ a run gave a value
    }
    deriving (Eq, Show)

{- | compare the readers on a closed term. where the semantics knows the value, the kernel and the core have to
find it and no other one, and a run has to find it when every part has a value. everywhere else a value that
one reader finds must not be another one than that of the others.
-}
agreement :: Context -> GlobalEnv -> Kind -> Term -> Agreement
agreement context environment kind term = case elaborated (termSource term) of
    Left failure -> Agreement ["the elaborator refuses it: " ++ failure] False (Just "not elaborated") False
    Right written ->
        let limit = either (Just . takeWhile (/= ' ') . show) (const Nothing) (lowered (fst written))
         in Agreement
                [complaint | (False, complaint) <- findings written ++ maybe (coreFindings written) (const []) limit]
                (known /= Nothing)
                limit
                (either (const False) (const True) (ran written))
  where
    known = lazyMeaning Map.empty term
    elaborated source = do
        parsed <- either (Left . show) Right (parseExpression ("(" <> source <> " :: " <> typeSource kind <> ")"))
        either (Left . show) (\(expression, _, _) -> Right (expression, parsed)) (synthesize context parsed)
    expressionOf value = either (const (Hole Nothing)) fst (elaborated (valueSource value))
    lowered expression = lowerCheckedTermWithType context [] (Just (typeExpression kind)) expression
    kernelGives (written, _) value = areDefinitionallyEqual (contextEnv context) written (expressionOf value)
    coreGives (written, _) value = do
        left <- either (Left . show) Right (lowered written)
        right <- either (Left . show) Right (lowered (expressionOf value))
        either (Left . show) Right (convertible environment left right)
    findings written = case known of
        Just value ->
            [ (kernelGives written value, "the kernel does not find " ++ show value)
            , (not (kernelGives written (otherValue value)), "the kernel finds " ++ show (otherValue value) ++ " too")
            , (maybe True (const (ran written == Right value)) (eagerMeaning term), "a run finds " ++ show (ran written) ++ " and not " ++ show value)
            , (either (const True) (== value) (ran written), "a run finds " ++ show (ran written) ++ " and not " ++ show value)
            ]
        Nothing -> [(either (const True) (== value) (ran written), "a run finds " ++ show (ran written) ++ " and not the value " ++ show value ++ " of the kernel") | Just value <- [kernelValue written]]
    coreFindings written = case (known, kernelValue written) of
        (Just value, _) ->
            [ (coreGives written value == Right True, "the core does not find " ++ show value ++ ": " ++ show (coreGives written value))
            , (coreGives written (otherValue value) == Right False, "the core finds " ++ show (otherValue value) ++ " too: " ++ show (coreGives written (otherValue value)))
            ]
        (Nothing, Just value) -> [(coreGives written value == Right True, "the core does not find the value " ++ show value ++ " of the kernel: " ++ show (coreGives written value))]
        (Nothing, Nothing) -> [(coreGives written (otherValue value) /= Right True, "the core contradicts the run, which finds " ++ show value) | Right value <- [ran written]]
    kernelValue (written, _) = normalValue (normalize (contextEnv context) written)
    ran (written, _) = case evalStrictClosed 1000000 (contextValues context) (constructorNames context) written of
        Left failure -> Left (show failure)
        Right (value, _) -> maybe (Left ("no value of the type: " ++ show value)) Right (strictValue value)

-- | the type as an elaborated expression.
typeExpression :: Kind -> Expression
typeExpression kind = either (const (Hole Nothing)) id (parseExpression (typeSource kind))

-- | a value of the same type that is not the given one.
otherValue :: Value -> Value
otherValue value = case value of
    NumberValue number -> NumberValue (number + 1)
    TruthValue truth -> TruthValue (not truth)
    LetterValue letter -> LetterValue (if letter == 'a' then 'b' else 'a')
    WordsValue text -> WordsValue (if null text then "a" else init text ++ [if last text == 'a' then 'b' else 'a'])
    NaturalValue count -> NaturalValue (count + 1)
    OptionalValue found -> OptionalValue (maybe (Just 'a') (const Nothing) found)

-- | the value that a normal form shows, or nothing when a part of it waits.
normalValue :: Expression -> Maybe Value
normalValue expression = case expression of
    Literal (LitInt number) -> Just (NumberValue number)
    Literal (LitChar letter) -> Just (LetterValue letter)
    Literal (LitString text) -> Just (WordsValue (Text.unpack text))
    Variable (Identifier "True") -> Just (TruthValue True)
    Variable (Identifier "False") -> Just (TruthValue False)
    Variable (Identifier "Zero") -> Just (NaturalValue 0)
    Application Explicit (Variable (Identifier "Succ")) count -> do
        NaturalValue before <- normalValue count
        Just (NaturalValue (before + 1))
    Application Implicit (Variable (Identifier "Nothing")) _ -> Just (OptionalValue Nothing)
    Application Explicit (Application Implicit (Variable (Identifier "Just")) _) letter -> do
        LetterValue found <- normalValue letter
        Just (OptionalValue (Just found))
    Application Implicit (Variable (Identifier "[]")) _ -> Just (WordsValue "")
    Application Explicit (Application Explicit (Application Implicit (Variable (Identifier ":")) _) letter) others -> do
        LetterValue first <- normalValue letter
        WordsValue rest <- normalValue others
        Just (WordsValue (first : rest))
    _ -> Nothing

-- | the value that a run gives.
strictValue :: StrictValue -> Maybe Value
strictValue value = case value of
    SValLit (LitInt number) -> Just (NumberValue number)
    SValLit (LitChar letter) -> Just (LetterValue letter)
    SValLit (LitString text) -> Just (WordsValue (Text.unpack text))
    SValCon (Identifier "True") [] -> Just (TruthValue True)
    SValCon (Identifier "False") [] -> Just (TruthValue False)
    SValCon (Identifier "Zero") [] -> Just (NaturalValue 0)
    SValCon (Identifier "Succ") [count] -> do
        NaturalValue before <- strictValue count
        Just (NaturalValue (before + 1))
    SValCon (Identifier "Nothing") [] -> Just (OptionalValue Nothing)
    SValCon (Identifier "Just") [letter] -> do
        LetterValue found <- strictValue letter
        Just (OptionalValue (Just found))
    SValCon (Identifier "[]") [] -> Just (WordsValue "")
    SValCon (Identifier ":") [letter, others] -> do
        LetterValue first <- strictValue letter
        WordsValue rest <- strictValue others
        Just (WordsValue (first : rest))
    _ -> Nothing

-- | how many terms were compared, and how many of them had a value in each way.
tally :: [Agreement] -> String
tally outcomes = unwords [show (length outcomes), "terms,", count agreementKnown, "with a known value,", count (null . agreementLimit), "read by the core,", count agreementRan, "with a value in a run,", count (not . null . agreementComplaints), "with a difference"]
  where
    count part = show (length (filter part outcomes))

-- | compare the readers on some terms of each type, and ask that most of them have a known value.
testReaderAgreement :: Context -> IO ()
testReaderAgreement preludeContext = do
    environment <- orFail "the prelude in the core" (lowerCheckedContext preludeContext)
    let outcomes = [(source, agreement preludeContext environment kind term) | kind <- kinds, (term, source) <- samples kind]
    mapM_ (\(source, outcome) -> assert (null (agreementComplaints outcome)) (Text.unpack source ++ "\n" ++ unlines (agreementComplaints outcome))) outcomes
    let share part = length (filter (part . snd) outcomes)
    assert (2 * share agreementKnown > length outcomes) ("few terms have a known value, so little is compared: " ++ tally (map snd outcomes))
    assert (2 * share (null . agreementLimit) > length outcomes) ("the core reads few of the terms: " ++ tally (map snd outcomes))
  where
    samples kind = take 25 (go (Seed (2026 + fromIntegral (fromEnum kind))))
      where
        go seed = let (term, next) = runGenerator (closedTerm kind) 24 seed in (term, termSource term) : go next
