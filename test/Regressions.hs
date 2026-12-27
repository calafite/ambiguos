{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-11-29
-- modified: 2026-12-27

module Regressions (
    testRegressions,
) where

import AST (Expression (..), Identifier (..), UniverseLevel (..), Visibility (..))
import Automata.DFA (compileNFAToDFA, exportDFAToJSON)
import Automata.NFA (compileRegexToNFA)
import Automata.Parser (parseRegex)
import qualified Control.Exception as Exception
import Control.Monad (unless)
import qualified Core.Lower as CoreLower
import qualified Core.Validate as CoreValidate
import Data.Either (isLeft, isRight)
import Data.List (isInfixOf)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import qualified Data.Text.IO as TextIO
import Evaluation (Value (..), evaluate, quote)
import qualified Module
import Parser (parseExpressionWith, parseProgramWith)
import Pretty (prettyExpression)
import Repl.Load (renderModuleErrorWithSource)
import System.Directory (createDirectoryIfMissing, createFileLink, getTemporaryDirectory, removePathForcibly)
import System.Exit (exitFailure)
import TypeChecker (Context (..), TypeDiagnostic (..), checkStatements, emptyContext, synthesize)
import TypeChecker.Declarations.Data (checkDataDeclaration)
import TypeChecker.Diagnostics (renderTypeDiagnostic)
import TypeChecker.Meta (orderedMetaIds)
import TypeChecker.RunEnvironment (runtimeEnvironment)
import TypeChecker.Types (TypeError (..), UnivConstraint (..))
import TypeChecker.Universe (checkConstraints)

data Probe
    = Evaluates Text Text
    | Total Text
    | Accepts Text
    | Rejects Text
    | HasStoredType Identifier Text
    | RejectsExpression Text
    | RejectsWith Text Text
    | Stuck Text

-- | parses and typechecks source, returning its updated context or diagnostic.
tryDefine :: Context -> Text -> Either String Context
tryDefine context source = case parseProgramWith (contextFixities context) source of
    Left err -> Left ("parse error: " ++ show err)
    Right statements -> case checkStatements context statements of
        Left err -> Left ("type error: " ++ show err ++ "\n" ++ Text.unpack (renderTypeDiagnostic Nothing Nothing err))
        Right (updated, _, _) -> Right updated

-- | parses, elaborates, and evaluates an expression as a run in the given context does.
tryEval :: Context -> Text -> Either String Value
tryEval context source = case parseExpressionWith (contextFixities context) source of
    Left err -> Left ("parse error: " ++ show err)
    Right expression -> case synthesize context expression of
        Left err -> Left ("type error: " ++ show err)
        Right (elaborated, _, _) -> Right (evaluate (runtimeEnvironment context) elaborated)

-- | runs one regression probe and returns all failures it observes.
runProbe :: Context -> Probe -> IO [String]
runProbe context probe = case probe of
    Evaluates source expected -> case (tryEval context source, tryEval context expected) of
        (Right actual, Right wanted)
            | sameRuntimeValue actual wanted -> pure []
            | otherwise -> pure [Text.unpack source ++ " evaluated to " ++ renderValue actual ++ ", expected " ++ renderValue wanted]
        (Left err, _) -> pure [Text.unpack source ++ ": " ++ err]
        (_, Left err) -> pure ["expected value " ++ Text.unpack expected ++ ": " ++ err]
    Total source -> case tryEval context source of
        Left err -> pure [Text.unpack source ++ ": " ++ err]
        Right value -> do
            outcome <- Exception.try (Exception.evaluate (length (show (quote Set.empty value)))) :: IO (Either Exception.SomeException Int)
            pure [Text.unpack source ++ " threw " ++ show err | Left err <- [outcome]]
    Accepts source -> pure [Text.unpack source ++ " should be accepted: " ++ err | Left err <- [tryDefine context source]]
    Rejects source -> pure [Text.unpack source ++ " should be rejected" | Right _ <- [tryDefine context source]]
    HasStoredType name expected -> case Map.lookup name (contextTypes context) of
        Nothing -> pure [Text.unpack (unIdentifier name) ++ " has no stored type"]
        Just actual
            | prettyExpression actual == expected -> pure []
            | otherwise -> pure [Text.unpack (unIdentifier name) ++ " has stored type " ++ Text.unpack (prettyExpression actual) ++ ", expected " ++ Text.unpack expected]
    Stuck source -> case tryEval context source of
        Right (VPrimOp _ _) -> pure []
        Right other -> pure [Text.unpack source ++ " should stay stuck, got " ++ renderValue other]
        Left err -> pure [Text.unpack source ++ ": " ++ err]
    RejectsExpression source -> pure [Text.unpack source ++ " should be rejected" | Right _ <- [tryEval context source]]
    RejectsWith source needle -> case tryDefine context source of
        Right _ -> pure [Text.unpack source ++ " should be rejected"]
        Left err
            | Text.unpack needle `isInfixOf` err -> pure []
            | otherwise -> pure [Text.unpack source ++ " should be rejected mentioning " ++ Text.unpack needle ++ ", got: " ++ err]

-- | renders runtime values concisely for regression diagnostics.
renderValue :: Value -> String
renderValue value = case value of
    VLit literal -> show literal
    VCon name arguments ->
        show name ++ show [renderValue argument | (Explicit, argument) <- arguments]
    VPrimType primitive -> show primitive
    VNeutral neutral -> show neutral
    VRefl _ _ -> "Refl"
    VLambda{} -> "<function>"
    VPi{} -> "<function type>"
    _ -> "<value>"

-- | compares observable runtime values while ignoring implicit arguments.
sameRuntimeValue :: Value -> Value -> Bool
sameRuntimeValue (VLit left) (VLit right) = left == right
sameRuntimeValue (VCon leftName leftArgs) (VCon rightName rightArgs) =
    leftName == rightName
        && sameRuntimeArgs (filter ((== Explicit) . fst) leftArgs) (filter ((== Explicit) . fst) rightArgs)
  where
    -- \| compares constructor arguments pairwise after filtering visibility.
    sameRuntimeArgs [] [] = True
    sameRuntimeArgs ((_, left) : ls) ((_, right) : rs) =
        sameRuntimeValue left right && sameRuntimeArgs ls rs
    sameRuntimeArgs _ _ = False
sameRuntimeValue left right = left == right

-- | checks shared setup once, then runs each probe against its context.
runGroup :: Context -> String -> Text -> [Probe] -> IO [String]
runGroup context label setup probes = case tryDefine context setup of
    Left err -> pure [label ++ ": setup failed: " ++ err]
    Right extended -> map ((label ++ ": ") ++) . concat <$> mapM (runProbe extended) probes

-- | loads one named module fixture from the test fixture directory.
loadFixture :: FilePath -> IO (Either Module.ModuleError Context)
loadFixture name = Module.loadModule ("test/fixtures/" ++ name)

-- | runs syntax, type, evaluation, import, and module regression checks.
testRegressions :: Context -> IO ()
testRegressions prelude = do
    groups <-
        sequence
            [ runGroup
                prelude
                "patterns"
                patternSetup
                [ Evaluates "not False" "True"
                , Evaluates "ifThenElse False 1 2" "2"
                , Evaluates "addition Zero (Succ Zero)" "Succ Zero"
                , Evaluates "isOne (Succ (Succ Zero))" "False"
                , Evaluates "isOne (Succ Zero)" "True"
                , Evaluates "pick True [5] 9" "5"
                , Evaluates "pick True [] 9" "9"
                , Evaluates "pick False [] 9" "0"
                , Evaluates "positive (Just 3)" "3"
                , Evaluates "positive (Just (0 - 3))" "0"
                , Evaluates "positive Nothing" "0"
                , Evaluates "nestedJust (Just (Just (Succ Zero)))" "Succ Zero"
                , Evaluates "nestedJust (Just Nothing)" "Zero"
                , Evaluates "whole (Just 2)" "Just 2"
                , Evaluates "whole (Just (0 - 2))" "(Nothing :: Maybe Int)"
                , Evaluates "isMinusOne (0 - 1)" "True"
                , Evaluates "isMinusOne 1" "False"
                , Evaluates "unitFn ()" "1"
                , Evaluates "firstTwo [1, 2]" "3"
                , Evaluates "firstTwo [1]" "0"
                , Evaluates "greet \"hi\"" "1"
                , Evaluates "greet \"ho\"" "0"
                , Evaluates "whereFn 3" "7"
                , Evaluates "multi 2" "6"
                , Evaluates "describe True" "1"
                , Evaluates "describe False" "0"
                , Evaluates "double (Succ Zero)" "Succ (Succ Zero)"
                ]
            , runGroup
                prelude
                "expressions"
                ""
                [ Evaluates "5 > 3" "True"
                , Evaluates "3 > 5" "False"
                , Evaluates "1 == 1 && 2 < 3" "True"
                , Evaluates "1 < 2 || 2 < 1 && 3 /= 3" "True"
                , Evaluates "(1 == 2) == False" "True"
                , RejectsExpression "1 == 2 == False"
                , RejectsExpression "1 < 2 == True"
                , Evaluates "3 >= 5" "False"
                , Evaluates "5 >= 5" "True"
                , Evaluates "2.5 > 1.5" "True"
                , Evaluates "1.5 > 2.5" "False"
                , Evaluates "1.5 >= 2.5" "False"
                , Evaluates "2.5 >= 2.5" "True"
                , Evaluates "-1.5" "0.0 - 1.5"
                , Evaluates "1.5e10" "15000000000.0"
                , Evaluates "let (x, y, z) = (10, 20, 30) in x + y + z" "60"
                , Evaluates "case Just 3 of { m@(Just x) -> x ; _ -> 0 }" "3"
                , Evaluates "case 5 of { x | x > 10 -> 1 | x > 3 -> 2 ; _ -> 3 }" "2"
                , Evaluates "case 2 of { x | x > 10 -> 1 | x > 3 -> 2 ; _ -> 3 }" "3"
                , Evaluates "case Just 1 of { Just x | Just y <- Just (x + 1) -> y ; _ -> 0 }" "2"
                , Evaluates "(1 :: Float) + 2.5" "3.5"
                , Evaluates "(identity :: Int -> Int) 5" "5"
                , Evaluates "fst ((1, 2) :: (Int, Int))" "1"
                , Evaluates "(==) 1 2" "False"
                , Evaluates "(==) 2 2" "True"
                , Evaluates "and True False" "False"
                , Evaluates "True && True" "True"
                , Evaluates "or False True" "True"
                , Evaluates "False || False" "False"
                , Evaluates "fst (1, 2)" "1"
                , Evaluates "snd (1, 2)" "2"
                , Evaluates "(compare 2 3)" "LT"
                , Evaluates "(compare 2.5 2.5)" "EQ"
                , Evaluates "(compare 'a' 'b')" "LT"
                , Evaluates "(+) 1 2" "3"
                , Evaluates "(+) 1.5 2.5" "4.0"
                , Evaluates "(-) 5 2" "3"
                , Evaluates "(-) 5.0 2.5" "2.5"
                , Evaluates "(*) 3 4" "12"
                , Evaluates "(*) 1.5 2.0" "3.0"
                , Evaluates "(/) 6 2" "3"
                , Evaluates "(/) 5.0 2.0" "2.5"
                , Evaluates "[1, 2] == [1, 2]" "True"
                , Evaluates "Just 2 == Just 2" "True"
                , Evaluates "Nothing == (Nothing :: Maybe Int)" "True"
                , Evaluates "Succ Zero == Succ Zero" "True"
                , Evaluates "Unit == Unit" "True"
                , Evaluates "[1, 2] <> [3]" "([1, 2, 3] :: List Int)"
                , Evaluates "(empty :: List Int)" "([] :: List Int)"
                , Evaluates "(++) [1] [2]" "([1, 2] :: List Int)"
                , Evaluates "\"ab\" ++ \"cd\"" "\"abcd\""
                , Evaluates "[1, 2] ++ [3]" "([1, 2, 3] :: List Int)"
                , Evaluates "primFloatSqrt 4.0" "2.0"
                , Evaluates "primFloatNeg 1.5" "0.0 - 1.5"
                , Evaluates "primFloatTruncate 2.7" "2"
                , Evaluates "truncate 2 3.14156" "3.14"
                , Evaluates "truncate 0 3.14156" "3.0"
                , Evaluates "truncate 2 (0.0 - 3.14156)" "0.0 - 3.14"
                , Evaluates "truncate (0 - 1) 3.14156" "3.0"
                , Evaluates "primNatToInt (Succ (Succ Zero))" "2"
                , Evaluates "primStringIndex \"abc\" 1" "Just 'b'"
                , Evaluates "primStringIndex \"abc\" 7" "(Nothing :: Maybe Char)"
                , Evaluates "primIntDiv 7 0" "0"
                , Evaluates "primIntMod 7 0" "7"
                , Accepts "zeroDivRefl :: Id Int (primIntDiv 1 0) 0\nzeroDivRefl = Refl Int 0"
                , Rejects "wrongZeroDivRefl :: Id Int (primIntDiv 1 0) 1\nwrongZeroDivRefl = Refl Int 1"
                , Accepts "zeroModRefl :: Id Int (primIntMod 7 0) 7\nzeroModRefl = Refl Int 7"
                , Rejects "wrongZeroModRefl :: Id Int (primIntMod 7 0) 0\nwrongZeroModRefl = Refl Int 0"
                , Accepts "zeroDivByRun :: Id Bool (primIntEq (primIntDiv 1 0) 0) True\nzeroDivByRun = byRun (primIntEq (primIntDiv 1 0) 0)"
                , Rejects "wrongZeroDivByRun :: Id Bool (primIntEq (primIntDiv 1 0) 1) True\nwrongZeroDivByRun = byRun (primIntEq (primIntDiv 1 0) 1)"
                , Accepts "zeroModByRun :: Id Bool (primIntEq (primIntMod 7 0) 7) True\nzeroModByRun = byRun (primIntEq (primIntMod 7 0) 7)"
                , Rejects "wrongZeroModByRun :: Id Bool (primIntEq (primIntMod 7 0) 0) True\nwrongZeroModByRun = byRun (primIntEq (primIntMod 7 0) 0)"
                , Evaluates "primFloatToInt 1e999" "0"
                , Evaluates "primFloatToInt (primFloatNeg 1e999)" "0"
                , Accepts "infinityToIntRefl :: Id Int (primFloatToInt 1e999) 0\ninfinityToIntRefl = Refl Int 0"
                , Rejects "wrongInfinityToIntRefl :: Id Int (primFloatToInt 1e999) 1\nwrongInfinityToIntRefl = Refl Int 1"
                , Accepts "negativeInfinityToIntRefl :: Id Int (primFloatToInt (primFloatNeg 1e999)) 0\nnegativeInfinityToIntRefl = Refl Int 0"
                , Accepts "infinityToIntByRun :: Id Bool (primIntEq (primFloatToInt 1e999) 0) True\ninfinityToIntByRun = byRun (primIntEq (primFloatToInt 1e999) 0)"
                , Rejects "wrongInfinityToIntByRun :: Id Bool (primIntEq (primFloatToInt 1e999) 1) True\nwrongInfinityToIntByRun = byRun (primIntEq (primFloatToInt 1e999) 1)"
                , Accepts "negativeInfinityToIntByRun :: Id Bool (primIntEq (primFloatToInt (primFloatNeg 1e999)) 0) True\nnegativeInfinityToIntByRun = byRun (primIntEq (primFloatToInt (primFloatNeg 1e999)) 0)"
                , Rejects "wrongNegativeInfinityToIntByRun :: Id Bool (primIntEq (primFloatToInt (primFloatNeg 1e999)) 1) True\nwrongNegativeInfinityToIntByRun = byRun (primIntEq (primFloatToInt (primFloatNeg 1e999)) 1)"
                , Accepts "nanToIntByRun :: Id Bool (primIntEq (primFloatToInt (primFloatDiv 0.0 0.0)) 0) True\nnanToIntByRun = byRun (primIntEq (primFloatToInt (primFloatDiv 0.0 0.0)) 0)"
                , Rejects "wrongNanToIntByRun :: Id Bool (primIntEq (primFloatToInt (primFloatDiv 0.0 0.0)) 1) True\nwrongNanToIntByRun = byRun (primIntEq (primFloatToInt (primFloatDiv 0.0 0.0)) 1)"
                , Accepts "nanTruncateByRun :: Id Bool (primIntEq (primFloatTruncate (primFloatDiv 0.0 0.0)) 0) True\nnanTruncateByRun = byRun (primIntEq (primFloatTruncate (primFloatDiv 0.0 0.0)) 0)"
                , Rejects "wrongNanTruncateByRun :: Id Bool (primIntEq (primFloatTruncate (primFloatDiv 0.0 0.0)) 1) True\nwrongNanTruncateByRun = byRun (primIntEq (primFloatTruncate (primFloatDiv 0.0 0.0)) 1)"
                , Accepts "infinityTruncateByRun :: Id Bool (primIntEq (primFloatTruncate 1e999) 0) True\ninfinityTruncateByRun = byRun (primIntEq (primFloatTruncate 1e999) 0)"
                , Rejects "wrongInfinityTruncateByRun :: Id Bool (primIntEq (primFloatTruncate 1e999) 1) True\nwrongInfinityTruncateByRun = byRun (primIntEq (primFloatTruncate 1e999) 1)"
                , Accepts "negativeInfinityTruncateByRun :: Id Bool (primIntEq (primFloatTruncate (primFloatNeg 1e999)) 0) True\nnegativeInfinityTruncateByRun = byRun (primIntEq (primFloatTruncate (primFloatNeg 1e999)) 0)"
                , Rejects "wrongNegativeInfinityTruncateByRun :: Id Bool (primIntEq (primFloatTruncate (primFloatNeg 1e999)) 1) True\nwrongNegativeInfinityTruncateByRun = byRun (primIntEq (primFloatTruncate (primFloatNeg 1e999)) 1)"
                , Accepts "invalidCharRefl :: Id Char (primIntToChar 1114112) '\\0'\ninvalidCharRefl = Refl Char '\\0'"
                , Rejects "wrongInvalidCharRefl :: Id Char (primIntToChar 1114112) 'a'\nwrongInvalidCharRefl = Refl Char 'a'"
                , Accepts "invalidCharByRun :: Id Bool (primIntEq (primCharToInt (primIntToChar 1114112)) 0) True\ninvalidCharByRun = byRun (primIntEq (primCharToInt (primIntToChar 1114112)) 0)"
                , Rejects "wrongInvalidCharByRun :: Id Bool (primIntEq (primCharToInt (primIntToChar 1114112)) 1) True\nwrongInvalidCharByRun = byRun (primIntEq (primCharToInt (primIntToChar 1114112)) 1)"
                , Evaluates "primCharToInt (primIntToChar 1114112)" "0"
                , Evaluates "primCharToInt (primIntToChar (0 - 1))" "0"
                , Evaluates "primCharToInt (primIntToChar 55296)" "0"
                , Total "primIntPow 2 (0 - 1)"
                , Total "primIntToChar 1114112"
                , Total "primIntToChar (0 - 1)"
                , RejectsExpression "True + 1"
                , Rejects "absurd :: Id (Int -> Int -> Int) (\\a b -> a) (\\a b -> b)\nabsurd = Refl (Int -> Int -> Int) (\\a b -> a)"
                , Accepts "justSame :: (m :: Maybe Int) -> Id (Maybe Int) m m\njustSame Nothing = Refl (Maybe Int) Nothing\njustSame (Just x) = Refl (Maybe Int) (Just x)"
                , Accepts "symUse :: Id Nat Zero Zero\nsymUse = symmetry (Refl Nat Zero)"
                , Accepts "transUse :: Id Nat Zero Zero\ntransUse = transitivity (Refl Nat Zero) (Refl Nat Zero)"
                , Accepts "congUse :: Id Nat (Succ Zero) (Succ Zero)\ncongUse = congruence Succ (Refl Nat Zero)"
                ]
            , runGroup
                prelude
                "dependent class law type"
                "class Law a where\n    op :: a -> a\n    law :: (x :: a) -> Id a (op x) x"
                [ HasStoredType (Identifier "law") "{a :: Type} -> {{record :: Law a}} -> (x :: a) -> Id a (record.op x) x"
                , Accepts "instance Law Bool where\n    op x = x\n    law x = Refl Bool x\nproof :: Id Bool (op True) True\nproof = law True"
                ]
            , runGroup
                prelude
                "later class method references"
                ""
                [ RejectsWith "class Early a where\n    law :: (x :: a) -> Id a (op x) x\n    op :: a -> a" "'op' is declared later"
                , Accepts "class UnknownNameLaw a where\n    law :: (x :: a) -> Id a (opp x) x\n    op :: a -> a"
                , Accepts "class ShadowedLater a where\n    law :: (op :: a -> a) -> (x :: a) -> Id a (op x) x\n    op :: a -> a"
                ]
            , runGroup
                prelude
                "dependent class law instances"
                ""
                [ Rejects "class Law a where\n    op :: a -> a\n    law :: (x :: a) -> Id a (op x) x\ninstance Law Bool where\n    op x = not x\n    law x = Refl Bool x"
                , Accepts "class PairLaw a where\n    firstOp :: a -> a\n    secondOp :: a -> a\n    law :: (x :: a) -> Id a (firstOp (secondOp x)) x\ninstance PairLaw Bool where\n    firstOp x = x\n    secondOp x = x\n    law x = Refl Bool x"
                , Accepts "class ChainLaw a where\n    chainOp :: a -> a\n    firstLaw :: (x :: a) -> Id a (chainOp x) x\n    secondLaw :: (x :: a) -> Id (Id a (chainOp x) x) (firstLaw x) (firstLaw x)\ninstance ChainLaw Bool where\n    chainOp x = x\n    firstLaw x = Refl Bool x\n    secondLaw x = Refl (Id Bool x x) (Refl Bool x)"
                , Accepts "class BaseLaw a where\n    baseOp :: a -> a\ninstance BaseLaw Bool where\n    baseOp x = x\nclass BaseLaw a => DerivedLaw a where\n    derivedLaw :: (x :: a) -> Id a (baseOp x) x\ninstance DerivedLaw Bool where\n    derivedLaw x = Refl Bool x"
                , Rejects "class FalseBaseLaw a where\n    falseBaseOp :: a -> a\ninstance FalseBaseLaw Bool where\n    falseBaseOp x = not x\nclass FalseBaseLaw a => FalseDerivedLaw a where\n    falseDerivedLaw :: (x :: a) -> Id a (falseBaseOp x) x\ninstance FalseDerivedLaw Bool where\n    falseDerivedLaw x = Refl Bool x"
                , Accepts "class ParamLaw a where\n    paramOp :: a -> a\n    paramLaw :: (x :: a) -> Id a (paramOp x) x\ninstance ParamLaw Bool where\n    paramOp x = x\n    paramLaw x = Refl Bool x\ninstance ParamLaw a => ParamLaw (List a) where\n    paramOp values = values\n    paramLaw values = Refl _ values"
                , Rejects "class FalseParamLaw a where\n    falseParamOp :: a -> a\n    falseParamLaw :: (x :: a) -> Id a (falseParamOp x) x\ninstance FalseParamLaw a => FalseParamLaw (List a) where\n    falseParamOp values = []\n    falseParamLaw values = Refl _ values"
                , Accepts "class HigherLaw (f :: Type -> Type) where\n    higherOp :: f Nat -> f Nat\n    higherLaw :: (x :: f Nat) -> Id (f Nat) (higherOp x) x\ninstance HigherLaw List where\n    higherOp values = values\n    higherLaw values = Refl (List Nat) values"
                , Accepts "class ShadowLaw a where\n    shadowOp :: a -> a\n    shadowLaw :: (x :: a) -> Id a (shadowOp x) x\ninstance ShadowLaw Bool where\n    shadowOp x = x\n    shadowLaw shadowOp = Refl Bool shadowOp"
                , Rejects "class ShadowFalse a where\n    falseOp :: a -> a\n    falseLaw :: (x :: a) -> Id a (falseOp x) x\ninstance ShadowFalse Bool where\n    falseOp x = not x\n    falseLaw falseOp = Refl Bool falseOp"
                , Rejects "class RecursiveLaw a where\n    recursiveOp :: a -> a\n    recursiveLaw :: (x :: a) -> Id a (recursiveOp x) x\ninstance RecursiveLaw Bool where\n    recursiveOp x = not x\n    recursiveLaw x = recursiveLaw x"
                , Rejects "class MutualLaw a where\n    mutualOp :: a -> a\n    firstLaw :: (x :: a) -> Id a (mutualOp x) x\n    secondLaw :: (x :: a) -> Id a (mutualOp x) x\ninstance MutualLaw Bool where\n    mutualOp x = not x\n    firstLaw x = secondLaw x\n    secondLaw x = firstLaw x"
                , Rejects "class HelperLaw a where\n    helperOp :: a -> a\n    helperLaw :: (x :: a) -> Id a (helperOp x) x\nhelper :: {{d :: HelperLaw Bool}} -> (x :: Bool) -> Id Bool (d.helperOp x) x\nhelper d x = d.helperLaw x\ninstance HelperLaw Bool where\n    helperOp x = not x\n    helperLaw x = helper x"
                , Rejects "class MethodName (op :: Type) where\n    op :: op -> op\n    law :: (x :: op) -> Id op (op x) x\ninstance MethodName Bool where\n    op x = not x\n    law x = Refl Bool x"
                ]
            , runGroup
                prelude
                "dependent class law defaults"
                ""
                [ Accepts "class DefaultGiven a where\n    op :: a -> a\n    law :: (x :: a) -> Id a (op x) x\n    twice :: a -> a = \\x -> op (op x)\ninstance DefaultGiven Bool where\n    op x = x\n    law x = Refl Bool x\nproof :: Id Bool (twice True) True\nproof = law True"
                , Rejects "class DefaultLawOk a where\n    op :: a -> a\n    law :: (x :: a) -> Id a (op x) x = \\x -> Refl _ x\ninstance DefaultLawOk Bool where\n    op x = x\nproof :: Id Bool True True\nproof = law True"
                , Rejects "class FalseDefaultOp a where\n    op :: Bool -> Bool = \\x -> not x\n    law :: (x :: Bool) -> Id Bool (op x) x\ninstance FalseDefaultOp Nat where\n    law x = Refl Bool x"
                ]
            , runGroup
                prelude
                "class defaults"
                ""
                [ Rejects "import prelude\n\nclass Law a where\n    op :: a -> Nat\n    law :: a -> Void = \\x -> x"
                , Rejects "class Any a where\n    field :: a -> a = ?"
                , Rejects "class NestedHole a where\n    method :: a -> a = \\x -> ?"
                , Accepts "class UnusedDefault a where\n    method :: a -> Nat = \\x -> Zero"
                , Accepts "class IdentityDefault a where\n    method :: a -> a = \\x -> x"
                , Rejects "class LawDefault a where\n    op :: a -> a\n    law :: (x :: a) -> Id a (op x) x = \\x -> Refl _ x"
                , Rejects "class MissingDefault a where\n    method x = x"
                , Accepts "class DefaultUse a where\n    same :: a -> Bool\n    other :: a -> Bool = \\x -> same x"
                , Accepts "class DefaultPair a where\n    first :: a -> a = \\x -> second x\n    second :: a -> a = \\x -> first x"
                , Accepts "class Eq a => DefaultEq a where\n    different :: a -> a -> Bool = \\x y -> not (x == y)"
                , Accepts "class Two a b where\n    keep :: a -> b -> a = \\x y -> x"
                , Accepts "class ImplicitMethod a where\n    keep :: {b :: Type} -> a -> b -> a = \\x y -> x"
                , Accepts "class ConstantDefault a where\n    wrap :: Maybe a = Nothing"
                , Accepts "class WrapDefault a where\n    wrap :: a -> Maybe a = \\(x :: a) -> Just x"
                , Accepts "class ListDefault a where\n    wrap :: a -> List a = \\x -> x : []"
                , RejectsWith "class WrongDefault a where\n    wrap :: a -> Maybe a = \\x -> Just True" "TypeMismatch"
                ]
            , runGroup
                prelude
                "class parameters in defaults of instances"
                ""
                [ Accepts "class Wrap a where\n    point :: a\n    wrap :: a -> Maybe a = \\(x :: a) -> Just x\ninstance Wrap Bool where\n    point = True\nuse :: Id (Maybe Bool) (wrap True) (Just True)\nuse = Refl (Maybe Bool) (Just True)"
                , Accepts "class Wrap a where\n    point :: a\n    wrap :: a -> Maybe a = \\x -> Just {a} x\ninstance Wrap Bool where\n    point = True\nuse :: Id (Maybe Bool) (wrap True) (Just True)\nuse = Refl (Maybe Bool) (Just True)"
                , Accepts "class Wrap a where\n    point :: a\n    wrap :: a -> Maybe a = \\(x :: a) -> Just x\ninstance Wrap (List a) where\n    point = []\nuse :: Id (Maybe (List Bool)) (wrap [True]) (Just [True])\nuse = Refl (Maybe (List Bool)) (Just [True])"
                , Accepts "class Wrap b where\n    point :: b\n    wrap :: b -> Maybe b = \\(x :: b) -> Just x\ninstance Wrap (List a) where\n    point = []\nuse :: Id (Maybe (List Bool)) (wrap [True]) (Just [True])\nuse = Refl (Maybe (List Bool)) (Just [True])"
                , Rejects "class Wrap a where\n    point :: a\n    wrap :: a -> Maybe a = \\(x :: a) -> Just x\ninstance Wrap Bool where\n    point = True\nuse :: Id (Maybe Bool) (wrap True) (Just False)\nuse = Refl (Maybe Bool) (Just False)"
                ]
            , runGroup
                prelude
                "aliases and records"
                recordSetup
                [ Evaluates "fst same" "1"
                , Evaluates "origin.px + origin.py" "3"
                , Evaluates "getX origin" "1"
                , Rejects "typo :: Point\ntypo = Point { px = 1, py = 2, pz = 3 }"
                , Rejects "wrongField :: Int\nwrongField = origin.pz"
                ]
            , runGroup
                prelude
                "record punning and updates"
                recordUpdateSetup
                [ Evaluates "(mkAt 3 4).px" "3"
                , Evaluates "(mkAt 3 4).py" "4"
                , Evaluates "(mixed 9).px" "7"
                , Evaluates "(mixed 9).py" "9"
                , Evaluates "(let py = 5 in origin { px = 0, py }).py" "5"
                , Evaluates "(moveX 10 origin).px" "10"
                , Evaluates "(moveX 10 origin).py" "2"
                , Evaluates "(origin { py = 20 }).py" "20"
                , Evaluates "(origin { py = 20 }).px" "1"
                , Evaluates "origin { py = 20 }.py" "20"
                , Evaluates "((moveX 3 origin) { py = 8 }).px" "3"
                , Evaluates "((moveX 3 origin) { py = 8 }).py" "8"
                , Evaluates "(box.corner { px = 9 }).px" "9"
                , Evaluates "(box.corner { px = 9 }).py" "2"
                , Evaluates "(box { corner.px = 42 }).corner.px" "42"
                , Evaluates "(box { corner.px = 42 }).corner.py" "2"
                , Evaluates "(box { corner.px = 42 }).width" "5"
                , Evaluates "(box { corner.px = 1, corner.py = 9, width = 0 }).corner.py" "9"
                , Evaluates "(box { corner.px = 1, corner.py = 9, width = 0 }).width" "0"
                , Evaluates "(grow box).width" "6"
                , Evaluates "(grow box).corner.px" "1"
                , Evaluates "(wit { val = Succ Zero, same = Refl Nat (Succ Zero) }).val" "Succ Zero"
                , Accepts "setBoth :: Int -> Int -> Point -> Point\nsetBoth px py p = p { px, py }"
                , Accepts "moveBox :: Int -> Rect -> Rect\nmoveBox n r = r { corner.px = n, width = r.width + n }"
                , Accepts "depOk :: Witness\ndepOk = wit { val = Succ Zero, same = Refl Nat (Succ Zero) }"
                , Accepts "kStill :: Type\nkStill = kImp {Nat} Zero"
                , Evaluates "kImp {Nat} Zero" "Nat"
                , Accepts "useVar :: (t :: Type) -> t -> Type\nuseVar t x = kImp {t} x"
                , Accepts "useId :: Nat -> Nat\nuseId n = identity {Nat} n"
                , RejectsWith "badUpd :: Point\nbadUpd = origin { pz = 1 }" "UnknownField"
                , RejectsWith "badNested :: Rect\nbadNested = box { corner.pz = 1 }" "UnknownField"
                , RejectsWith "dupUpd :: Point\ndupUpd = origin { px = 1, px = 2 }" "DuplicateField"
                , RejectsWith "dupLit :: Point\ndupLit = Point { px = 1, px = 2, py = 3 }" "DuplicateField"
                , RejectsWith "dupNested :: Rect\ndupNested = box { corner = origin, corner.px = 1 }" "DuplicateField"
                , RejectsWith "missLit :: Point\nmissLit = Point { px = 1 }" "MissingField"
                , RejectsWith "pathLit :: Rect\npathLit = Rect { corner.px = 1, width = 2 }" "NestedFieldInLiteral"
                , RejectsWith "notRecord :: Nat\nnotRecord = three { px = 1 }" "NotARecordValue"
                , RejectsWith "depBad :: Witness\ndepBad = wit { val = Succ Zero }" "RecordUpdateDependency"
                , RejectsWith "retyped :: Point\nretyped = origin { px = True }" "TypeMismatch"
                , Evaluates "(natBox { count = 3 }).count" "3"
                , Evaluates "(natBox { item = Succ Zero }).item" "Succ Zero"
                , Rejects "boolBox :: Box Bool\nboolBox = natBox { item = True }"
                ]
            , runGroup
                prelude
                "record projection"
                recordUpdateSetup
                [ Evaluates "inc origin.px" "2"
                , Evaluates "addInts origin.px origin.py" "3"
                , Evaluates "box.corner.py" "2"
                , Evaluates "inc box.corner.px" "2"
                , Evaluates "inc (moveX 4 origin).px" "5"
                , Evaluates "inc (moveX 4 origin).py" "3"
                , Evaluates "(moveX 9 box.corner { py = 3 }).px" "9"
                , Evaluates "(moveX 9 box.corner { py = 3 }).py" "3"
                , Evaluates "inc origin { px = 6 }.px" "7"
                , Accepts "cornerX :: Rect -> Int\ncornerX r = inc r.corner.px"
                , Evaluates "(natBox { item = Succ Zero }).item" "Succ Zero"
                , RejectsExpression "origin.width"
                , RejectsExpression "three.px"
                , -- a local variable with the field name does not capture it.
                  Evaluates "(\\px p -> p.px) 0 origin" "1"
                , Evaluates "(\\py p -> p.py + py) 10 origin" "12"
                , Evaluates "let px = 5 in origin.px" "1"
                , Evaluates "(\\corner r -> r.corner.px) 0 box" "1"
                , Evaluates "(\\item b -> b.item) Zero natBox" "Zero"
                , Accepts "shadowed :: Int -> Point -> Int\nshadowed px p = p.px + px"
                , Accepts "whereShadowed :: Point -> Int\nwhereShadowed p = p.px\n  where\n    px = 0"
                , Accepts "projSame :: (p :: Point) -> Id Int p.px (px p)\nprojSame p = Refl Int (px p)"
                , Accepts "record DepPair :: Type where\n  constructor MkDepPair\n  fst :: Nat\n  snd :: Id Nat fst fst\ndepSnd :: (p :: DepPair) -> Id Nat p.fst p.fst\ndepSnd p = p.snd\ndepVal :: Id Nat Zero Zero\ndepVal = (DepPair { fst = Zero, snd = Refl Nat Zero }).snd"
                , Evaluates "wit.same" "Refl Nat Zero"
                , Rejects "projDiffer :: (p :: Point) -> Id Int p.px p.py\nprojDiffer p = Refl Int p.px"
                ]
            , runGroup
                prelude
                "shared field names"
                sharedFieldSetup
                [ Evaluates "first.val" "3"
                , Evaluates "second.val" "True"
                , Evaluates "(\\(val :: Int) (r :: First) -> r.val + val) 1 first" "4"
                , Evaluates "(first { val = 5 }).val" "5"
                , Evaluates "(second { val = False }).val" "False"
                , Accepts "useBoth :: First -> Second -> Int\nuseBoth f s = if s.val then f.val else 0"
                , -- when two records use one field name, an unknown record type
                  -- cannot be inferred from that field name alone.
                  RejectsExpression "(\\r -> r.val) first"
                ]
            , runGroup
                prelude
                "classes"
                classSetup
                [ Evaluates "area (Sq 3)" "9"
                , Evaluates "allEq Red Red" "True"
                , Evaluates "allEq Red Green" "False"
                , Evaluates "allEq 1 2" "False"
                , Evaluates "Box 1 == Box 1" "True"
                , Evaluates "Box Red == Box Green" "False"
                , Evaluates "(==) Red Green" "False"
                , Evaluates "unV (V 1 + V 2)" "3"
                , Evaluates "V 1 < V 2" "True"
                , Evaluates "V 3 >= V 4" "False"
                , Evaluates "addOne 41" "42"
                , Evaluates "measure (Marker 3)" "3"
                , Evaluates "twiceMeasure (Marker 3)" "6"
                , Evaluates "both 2 2" "True"
                , Evaluates "eqVal 1 1" "True"
                , Evaluates "eqVal True False" "False"
                , Evaluates "ltOrEq (V 1) (V 1)" "True"
                , Evaluates "ltOrEq (V 2) (V 1)" "False"
                , Evaluates "memptyAndMore [1, 2]" "([1, 2] :: List Int)"
                , Evaluates "listEqViaOrd [1, 2] [1, 2]" "True"
                , Evaluates "useChainA ChainVal" "42"
                , Evaluates "sameList 1" "True"
                , Evaluates "samePair 1" "False"
                , RejectsExpression "[] == []"
                , Evaluates "fmap (\\x -> x + 1) (Just 2)" "Just 3"
                , Evaluates "fmap (\\x -> x + 1) (Nothing :: Maybe Int)" "(Nothing :: Maybe Int)"
                , Evaluates "fmap (\\x -> x * 2) [1, 2, 3]" "([2, 4, 6] :: List Int)"
                , Evaluates "fmapInferred (\\x -> x + 1) (Just 4)" "Just 5"
                , Evaluates "fmapInferred (\\x -> x + 1) [1, 2]" "([2, 3] :: List Int)"
                , Evaluates "\"abc\" < \"abd\"" "True"
                , Evaluates "\"abd\" < \"abc\"" "False"
                , Evaluates "[1, 2] < [1, 3]" "True"
                , Evaluates "Pair 1 2 < Pair 1 3" "True"
                , Evaluates "(Left 1 :: Either Int Bool) < (Right False :: Either Int Bool)" "True"
                , Evaluates "Just Zero < Just (Succ Zero)" "True"
                , Evaluates "LT < EQ" "True"
                , Evaluates "Unit <= Unit" "True"
                , Evaluates "False < True" "True"
                , RejectsExpression "area (1 :: Int)"
                , Rejects "badEq :: a -> a -> Bool\nbadEq x y = x == y"
                , Rejects "data NoEq = NoEq Int\ninstance Ord NoEq where { compare = \\_ _ -> EQ; (<) = \\_ _ -> False; (<=) = \\_ _ -> True; (>) = \\_ _ -> False; (>=) = \\_ _ -> True }"
                , Rejects "instance Eq Int where { (==) = primIntEq; (/=) = primIntNeq }"
                , Rejects "instance Eq (Box Int) where { (==) = \\_ _ -> True; (/=) = \\_ _ -> False }"
                , Rejects "instance Eq a => Eq (List a) where { (==) = \\_ _ -> True; (/=) = \\_ _ -> False }"
                , Rejects "class MultiC1 a where { mc1 :: a -> Int }\nclass MultiC2 a where { mc2 :: a -> Int }\nclass (MultiC1 a, MultiC2 a) => MultiD a where { md :: a -> Int }\ndata OnlyC1 = OnlyC1\ninstance MultiC1 OnlyC1 where { mc1 = \\_ -> 1 }\ninstance MultiD OnlyC1 where { md = \\_ -> 2 }"
                , Accepts "class Functor2 f where { fmap2 :: (a -> b) -> f a -> f b }\ninstance Functor2 Maybe where { fmap2 _ Nothing = Nothing; fmap2 f (Just x) = Just (f x) }"
                , Evaluates "do { x <- Just 2; y <- Just 3; pure (x + y) }" "Just 5"
                , Evaluates "do { x <- Just 2; _ <- (Nothing :: Maybe Int); pure x }" "(Nothing :: Maybe Int)"
                , Evaluates "do { let z = 10; (a, b) <- Just (1, 2); pure (a + b + z) }" "Just 13"
                , Evaluates "do { let x = 1; let y = 2; Just (x + y) }" "Just 3"
                , Evaluates "do\n  let x = 1\n  let y = 2\n  Just (x + y)" "Just 3"
                , Evaluates "do\n  x <- Just 10\n  let y = x + 5\n  pure y" "Just 15"
                , Evaluates "do\n  let x = 1\n  do\n    y <- Just 2\n    pure (x + y)" "Just 3"
                , Evaluates "do { x <- [1, 2]; y <- [10, 20]; pure (x + y) }" "([11, 21, 12, 22] :: List Int)"
                , Evaluates "fmap (\\x -> x + 1) (Just 10)" "Just 11"
                , Accepts "ioProg :: IO Unit\nioProg = do\n  let msg = showInt 42\n  putStrLn msg\n  putStr \"ok\""
                , Accepts "helperVal :: Int\nhelperVal = 1\nmain :: IO Unit\nmain = do\n    let x = helperVal\n    let y = 2\n    putStrLn (showInt (x + y))"
                , Accepts "doNestedIO :: IO Unit\ndoNestedIO = do\n    x <- getLine\n    let y = x\n    do\n        putStrLn y\n    putStrLn \"done\""
                , Rejects "badIO :: IO Int -> Int\nbadIO x = case x of { _ -> 0 }"
                ]
            , runGroup
                prelude
                "arrays"
                ""
                [ Evaluates "primArrayLength (primArrayNew 3 'x')" "3"
                , Evaluates "primArrayLength (primArrayNew 0 'x')" "0"
                , Evaluates "primArrayGet (primArrayNew 3 7) 1" "7"
                , Evaluates "primArrayGet (primArraySet (primArrayNew 3 0) 1 9) 1" "9"
                , Evaluates "primArrayGet (primArraySet (primArrayNew 3 0) 1 9) 0" "0"
                , Evaluates "primArrayGet (primArrayNew 3 0) 1" "0"
                , Evaluates "primArrayLength (primArraySet (primArrayNew 3 0) 2 1)" "3"
                , Evaluates "primArrayGet (primArraySet (primArraySet (primArrayNew 3 0) 1 9) 1 5) 1" "5"
                , Evaluates "primArrayGet (primArraySet (primArraySet (primArrayNew 3 0) 0 4) 2 6) 0" "4"
                , Evaluates "primArrayGet (primArrayGet (primArrayNew 2 (primArrayNew 3 7)) 1) 2" "7"
                , Stuck "primArrayGet (primArrayNew 3 0) 3"
                , Stuck "primArrayGet (primArrayNew 3 0) (0 - 1)"
                , Stuck "primArrayLength (primArrayNew 1000001 0)"
                , Stuck "primArrayGet (primArraySet (primArrayNew 3 0) 5 1) 0"
                , Accepts "arrayLengthTyped :: Int\narrayLengthTyped = primArrayLength (primArrayNew 3 'x')"
                , Accepts "arrayElementTyped :: Char\narrayElementTyped = primArrayGet (primArraySet (primArrayNew 2 'a') 0 'b') 1"
                , Accepts "arrayKindTyped :: Array Int -> Array Int\narrayKindTyped a = a"
                , Rejects "arrayWrongElement :: Array Int\narrayWrongElement = primArraySet (primArrayNew 2 0) 0 'c'"
                , Rejects "arrayBareKind :: Array\narrayBareKind = primArrayNew 1 0"
                ]
            , runGroup
                prelude
                "checks"
                ""
                [ Rejects "identity :: Int -> Int\nidentity x = x"
                , Rejects "loop :: Nat -> Nat\nloop x = case x of { y -> loop y }"
                , Rejects "selfApply :: ((a :: Type) -> a -> a) -> ((a :: Type) -> a -> a)\nselfApply f = f ((a :: Type) -> a -> a) f"
                , Rejects "selfApplyInferred :: ((a :: Type) -> a -> a) -> ((a :: Type) -> a -> a)\nselfApplyInferred f = f _ f"
                , Rejects "data Universe = MkUniverse Type"
                , Rejects "type Kind = Type\ndata Code = MkCode Kind"
                , Rejects "typeInType :: Type\ntypeInType = Type"
                , Accepts "type Endo a = a -> a\ndoubleEndo :: Endo Int\ndoubleEndo x = x + x"
                , Accepts "polyIdentity :: (a :: Type) -> a -> a\npolyIdentity a x = x\nusePolyIdentity :: Nat\nusePolyIdentity = polyIdentity Nat Zero"
                , Rejects "spin :: Nat -> Nat -> Nat\nspin Zero y = y\nspin (Succ x) y = spin (Succ (Succ x)) x"
                , Rejects "down :: Int -> Int\ndown 0 = 0\ndown n = down (n - 1)"
                , Rejects "inGuard :: Nat -> Bool\ninGuard n | inGuard n = True\ninGuard _ = False"
                , Rejects "again :: List Nat -> List Nat\nagain xs = map (\\x -> x) (again xs)"
                , Rejects "passed :: Nat -> Nat\npassed n = identity passed n"
                , Rejects "regrow :: Nat -> Nat\nregrow Zero = Zero\nregrow (Succ n) = regrow (Succ n)"
                , Accepts "ack :: Nat -> Nat -> Nat\nack Zero n = Succ n\nack (Succ m) Zero = ack m (Succ Zero)\nack (Succ m) (Succ n) = ack m (ack (Succ m) n)"
                , Accepts "countDown :: Int -> Int\ncountDown n = if n <= 0 then 0 else countDown (n - 1)"
                , Accepts "second :: Nat -> Nat -> Nat\nsecond x Zero = x\nsecond x (Succ y) = second (Succ x) y"
                , Accepts "halve :: Nat -> Nat\nhalve Zero = Zero\nhalve (Succ Zero) = Zero\nhalve (Succ (Succ n)) = Succ (halve n)"
                , Rejects "bad :: Nat -> Nat\nbad x = case Succ x of { Succ y -> bad y }"
                , Accepts "fine :: Nat -> Nat\nfine Zero = Zero\nfine (Succ n) = fine n"
                , Accepts "viaAs :: List Int -> Int\nviaAs [] = 0\nviaAs whole@(_ : rest) = viaAs rest"
                , Rejects "type Not a = a -> Void\ndata Bad = MkBad (Not Bad)"
                , Rejects "short :: Int -> Int -> Int\nshort x = x\nshort x y = y"
                , Rejects "tooMany :: Maybe Int -> Int\ntooMany (Just a b) = a\ntooMany Nothing = 0"
                , Rejects "tooManyCase :: Maybe Int -> Int\ntooManyCase m = case m of { Just a b -> a ; Nothing -> 0 }"
                , Rejects "guardedOnlyCase :: Bool -> Int\nguardedOnlyCase b = case b of { _ | False -> 0 }"
                , Rejects "guardedConCase :: List Int -> Int\nguardedConCase xs = case xs of { (x : _) | False -> x ; [] -> 0 }"
                , Rejects "nestedRefutableCase :: List Int -> Int\nnestedRefutableCase xs = case xs of { [x] -> x ; [] -> 0 }"
                , Rejects "guardedPrimCase :: Int -> Int\nguardedPrimCase n = case n of { x | n > 0 -> x }"
                , Accepts "guardedWithFallbackCase :: Bool -> Int\nguardedWithFallbackCase b = case b of { True | False -> 0 ; _ | otherwise -> 1 }"
                , Accepts "nestedWithFallbackCase :: List Int -> Int\nnestedWithFallbackCase xs = case xs of { [x] -> x ; _ -> 0 }"
                , Rejects "otherwise = False\nbadGuard :: Bool -> Int\nbadGuard b = case b of { True | otherwise -> 1 ; False -> 2 }"
                , Rejects "data BadA = MkA (BadB -> Void)\ndata BadB = MkB BadA"
                , Rejects "data Small :: Type where\n  MkSmall :: Big -> Small\ndata Big :: Type 1 where\n  MkBig :: Type -> Big"
                , RejectsWith "data V2 (n :: Nat) (a :: Type) :: Type where\n  N2 :: V2 Zero a" "UniverseInconsistency"
                , RejectsWith "data Shifted (a :: Type) (b :: Type) :: Type where\n  Shift :: Shifted Nat b" "UniverseInconsistency"
                , RejectsWith "data Mixed (n :: Nat) (a :: Type) :: Type where\n  Keep :: Mixed n a\n  Move :: Mixed Zero Nat" "UniverseInconsistency"
                , RejectsWith "data Family (n :: Nat) (f :: Nat -> Type) :: Type where\n  MkFamily :: Family Zero f" "UniverseInconsistency"
                , Accepts "data Indexed (a :: Type) (n :: Nat) :: Type where\n  Start :: Indexed a Zero"
                , Accepts "data Unused (n :: Nat) (a :: Type) :: Type where\n  Fixed :: Unused Zero Nat"
                , Accepts "data Raised (n :: Nat) (a :: Type) :: Type 1 where\n  Lift :: Raised Zero a"
                , Rejects "fLoop x = gLoop x\ngLoop x = fLoop x"
                , Rejects "swapBad :: Nat -> Nat -> Nat\nswapBad Zero y = y\nswapBad (Succ x) y = swapHelper y (Succ (Succ x))\nswapHelper :: Nat -> Nat -> Nat\nswapHelper x y = swapBad x y"
                , Accepts "swapOk :: Nat -> Nat -> Nat\nswapOk Zero y = y\nswapOk (Succ x) y = swapOkHelper y x\nswapOkHelper :: Nat -> Nat -> Nat\nswapOkHelper x y = swapOk x y"
                , Accepts "partial pLoopA :: Int -> Int\npLoopA x = pLoopB x\npartial pLoopB :: Int -> Int\npLoopB x = pLoopA x"
                , Accepts "idSeq x = x\npairSeq = Pair (idSeq 1) (idSeq True)"
                , Accepts "partial loop x = loop x"
                , RejectsWith "data Negated (a :: Type) :: Type where\n  MkNeg :: (a -> Void) -> Negated a\ndata Bad :: Type where\n  B :: Negated Bad -> Bad" "NonStrictlyPositive"
                , RejectsWith "data Bad2 :: Type where\n  C :: ((Bad2 -> Unit) -> Unit) -> Bad2" "NonStrictlyPositive"
                , RejectsWith "data Fake :: Type where\n  MkFake :: Void" "InvalidConstructorReturnType"
                , Rejects "data Void :: Type where\n  FakeVoid :: Void"
                , RejectsWith "data Wrap (a :: Type) :: Type where\n  MkWrap :: Wrap" "InvalidConstructorReturnType"
                , RejectsWith "record BadRec :: Type where\n  constructor MkBadRec\n  run :: BadRec -> Void" "NonStrictlyPositive"
                , Accepts "type ImpEndo {a :: Type} = a -> a\nuseImpEndo :: ImpEndo {Int}\nuseImpEndo x = x"
                , Rejects "cast :: (Type -> Type) -> (Type 1 -> Type)\ncast f = f"
                , Rejects "data Contra (a :: Type 2) :: Type 2 where\n  MkContra :: (a -> Void) -> Contra a\ncoerceContra :: Contra Type -> Contra (Type 1)\ncoerceContra x = x"
                , Rejects "lowest :: Type 0\nlowest = Type"
                , Accepts "above :: Type 1\nabove = Type"
                , RejectsWith "up :: Type 1\nup = Nat" "TypeMismatch"
                , RejectsWith "id0 :: (a :: Type 1) -> a -> a\nid0 _ x = x\nokCum :: Nat\nokCum = id0 Nat Zero" "TypeMismatch"
                , RejectsWith "flat :: Type 1\nflat = Nat -> Nat" "TypeMismatch"
                , RejectsWith "pick :: {a :: Type 1} -> (x :: a) -> Nat\npick _ = Zero\nuse :: Nat\nuse = pick Zero" "TypeMismatch"
                , RejectsWith "down :: Type\ndown = Type -> Nat" "TypeMismatch"
                , Accepts "arrowAbove :: Type 1\narrowAbove = Type -> Nat"
                , Accepts "id1 :: (a :: Type 1) -> a -> a\nid1 _ x = x\nuseId1 :: Type\nuseId1 = id1 Type Nat"
                , Accepts "propIsType :: Type\npropIsType = Prop"
                , Rejects "propAbove :: Type 1\npropAbove = Prop"
                , Evaluates "(\\a a x -> x) Int Bool 1" "1"
                , Evaluates "let captureCheck :: (a :: Type) -> (b :: Type) -> a -> b -> a = \\a a x y -> x in captureCheck Int Bool 1 True" "1"
                , Evaluates "(\\a (x :: a) a (y :: a) -> x) Int 1 Bool True" "1"
                , RejectsExpression "(\\a (x :: a) a (y :: a) -> x) Int 1 Bool True :: Bool"
                , Rejects "captureInserted :: (a :: Type) -> a -> ({a :: Type} -> Int -> a)\ncaptureInserted a x = \\y -> x"
                , Accepts "wildLam :: Nat -> Nat\nwildLam = \\_ -> Zero"
                , Rejects "exploitZero :: {P :: Nat -> Type} -> Id Type (P Zero) (Id Nat Zero Zero) -> (P (Succ Zero) -> Id Nat (Succ Zero) (Succ Zero)) -> Unit\nexploitZero _ _ = unit\nbadZeroUse :: Unit\nbadZeroUse = exploitZero Refl (\\x -> x)"
                , Rejects "outerF :: {F :: (A :: Type) -> A} -> ({P :: ((A :: Type) -> A) -> Type} -> Id Type (P F) Nat -> Unit) -> Unit\nouterF k = k Refl"
                , RejectsExpression "(case True as _ return Nat of { True -> Zero; False -> Zero }) :: Void"
                , RejectsExpression "(case True as _ return 123 of { True -> Zero; False -> Zero }) :: Nat"
                , RejectsExpression "(case (1 :: Int) as _ return Nat of { 0 -> True; _ -> Zero }) :: Nat"
                , Evaluates "(case (0 :: Int) as _ return Nat of { 0 -> Zero; _ -> Succ Zero })" "Zero"
                , RejectsWith "data Weird :: Type 1 where\n  MkWeird :: (Weird :: Type) -> Weird" "InvalidConstructorReturnType"
                , RejectsWith "data WeirdP (WeirdP :: Type 1 -> Type) :: Type 1 where\n  MkWeirdP :: WeirdP Type" "InvalidConstructorReturnType"
                , RejectsWith "record BadRecField :: Type where\n  BadRecField :: Type" "InvalidConstructorReturnType"
                , RejectsWith "record BadRecParam (BadRecParam :: Type) :: Type where\n  val :: Int" "InvalidConstructorReturnType"
                , RejectsWith "record Impred (a :: Type 5) :: Type where\n  val :: a" "UniverseInconsistency"
                , Accepts "record ParamIdx (a :: Type) :: a -> Type where\n  constructor MkParamIdx\n  val :: Int"
                , RejectsWith "True = False" "CannotRedefineName"
                , RejectsWith "Bool = Int" "CannotRedefineName"
                , RejectsWith "data Bool = MyTrue | MyFalse" "CannotRedefineName"
                , RejectsWith "data MyBool = True | MyFalse" "CannotRedefineName"
                , Rejects "mkList :: {t :: Type} -> List t\nmkList = []\nwithInner :: {m :: Type} -> ((a :: Type) -> a -> Pair m m) -> Unit\nwithInner _ = unit\nescapeNested :: Unit\nescapeNested = withInner (\\a x -> Pair mkList [x])"
                , Accepts "letInst :: {{Eq Int}} -> Int -> Int -> Bool\nletInst = let dummy = 1 in (==)"
                , Evaluates "let letInst :: {{Eq Int}} -> Int -> Int -> Bool = let dummy = 1 in (==) in letInst 3 3" "True"
                , Evaluates "let letInst :: {{Eq Int}} -> Int -> Int -> Bool = let dummy = 1 in (==) in letInst 3 4" "False"
                ]
            , runGroup
                prelude
                "mutual recursion"
                mutualSetup
                [ Evaluates "isEvenNat (Succ (Succ Zero))" "True"
                , Evaluates "isEvenNat (Succ (Succ (Succ Zero)))" "False"
                , Evaluates "isOddNat (Succ Zero)" "True"
                , Evaluates "inferredEven (Succ (Succ Zero))" "True"
                , Evaluates "inferredOdd (Succ (Succ Zero))" "False"
                , Evaluates "fwdEven (Succ (Succ Zero))" "True"
                , Evaluates "whereParity (Succ (Succ (Succ Zero)))" "False"
                , Evaluates "treeSize (Node (FCons (Leaf 1) (FCons (Node (FCons (Leaf 2) FNil)) FNil)))" "2"
                ]
            , runGroup
                prelude
                "indexed families"
                indexedSetup
                [ Evaluates "vhead (VCons 10 (VCons 20 VNil))" "10"
                , Evaluates "vhead (vtail (VCons 10 (VCons 20 VNil)))" "20"
                , Evaluates "vhead (vappend (VCons 1 VNil) (VCons 2 VNil))" "1"
                , Evaluates "vhead (vmap (\\x -> x + 1) (VCons 4 VNil))" "5"
                , Evaluates "vhead2 (VCons2 99 VNil2)" "99"
                , Evaluates "vhead3 (VCons3 77 VNil3)" "77"
                , Evaluates "finToNat (FS (FZ {Zero}))" "Succ Zero"
                , Evaluates "sym (Refl Nat Zero)" "Refl Nat Zero"
                , Evaluates "trans (Refl Nat Zero) (Refl Nat Zero)" "Refl Nat Zero"
                , Evaluates "cong Succ (Refl Nat Zero)" "Refl Nat (Succ Zero)"
                , Evaluates "subst (\\_ -> Int) (Refl Nat Zero) 42" "42"
                , Evaluates "symExplicit (Refl Nat Zero)" "Refl Nat Zero"
                , Evaluates "reflVal (Refl Int 9)" "9"
                , Rejects "vheadBad :: Vec a n -> a\nvheadBad (VCons x _) = x"
                , Rejects "vheadAbsurd :: Vec a (Succ n) -> a\nvheadAbsurd VNil = VNil"
                , Rejects "badId :: Id Nat Zero (Succ Zero) -> Int\nbadId Refl = 0"
                , Rejects "missingRefl :: Id a x y -> Int\nmissingRefl prf = case prf of {}"
                , Rejects "getNat :: Maybe Nat -> Nat\ngetNat (Just x) = x\ngetNat Nothing = Zero\nabsurdOccurs :: (v :: Maybe Nat) -> Id (Maybe Nat) v (Just (getNat v)) -> Void\nabsurdOccurs v p = case p of {}"
                , Rejects "absurdStr :: Id (List Char) \"\" [] -> Void\nabsurdStr p = case p of {}"
                , Rejects "absurdNan :: Id Float (primFloatDiv 0.0 0.0) (primFloatDiv 0.0 0.0) -> Void\nabsurdNan p = case p of {}"
                , Rejects "badNegZero :: Id Float (-0.0) 0.0\nbadNegZero = Refl Float (-0.0)"
                , Accepts "strictReflVal :: Id Bool (reflVal (Refl Int 42) == 42) True\nstrictReflVal = byRun (reflVal (Refl Int 42) == 42)"
                ]
            , runGroup
                prelude
                "proof automation"
                proofSetup
                [ Accepts ("chainZero :: (n :: Nat) -> Id Nat (addition Zero (addition n Zero)) n\nchainZero n =\n    addition Zero (addition n Zero)\n        ==<> addition n Zero\n        ==< plusZero n\n        >== qed n")
                , Accepts ("chainSucc :: (x y :: Nat) -> Id Nat x y -> Id Nat (addition Zero (Succ x)) (Succ (addition y Zero))\nchainSucc x y p =\n    addition Zero (Succ x) ==< Refl\n    >== Succ x ==< cong Succ p\n    >== Succ y ==< cong Succ (symmetry (plusZero y))\n    >== qed (Succ (addition y Zero))")
                , Rejects ("chainWrong :: (n :: Nat) -> Id Nat (addition Zero n) n\nchainWrong n = addition Zero n ==< Refl >== Succ n ==< Refl >== qed n")
                , Accepts "reflectAdd :: Id Nat (addition three four) seven\nreflectAdd = fromYes (decEq (addition three four) seven) Unit"
                , Accepts "reflectMul :: Id Nat (multiplication three four) (addition seven (addition four (Succ Zero)))\nreflectMul = fromYes (decEqNat (multiplication three four) (addition seven (addition four (Succ Zero)))) Unit"
                , RejectsWith "reflectFalse :: Id Nat (addition three four) four\nreflectFalse = fromYes (decEq (addition three four) four) Unit" "VoidType"
                , RejectsWith "reflectFalseMul :: Id Nat (multiplication three three) seven\nreflectFalseMul = fromYes (decEq (multiplication three three) seven) Unit" "VoidType"
                , Accepts "isYesImplicit :: IsYes (decEq three three)\nisYesImplicit = Unit"
                , Accepts "isYesExplicit :: IsYes {Id Nat three three} (decEq three three)\nisYesExplicit = Unit"
                , Accepts "fromYesExplicit :: Id Nat four four\nfromYesExplicit = fromYes {Id Nat four four} (decEq four four) Unit"
                , Accepts "isYesArg :: (d :: Dec (Id Nat four four)) -> IsYes d -> Id Nat four four\nisYesArg d evidence = fromYes d evidence"
                , RejectsWith "isYesNo :: IsYes (decEq three four)\nisYesNo = Unit" "VoidType"
                , Rejects "isYesWrongProp :: IsYes {Nat} (decEq three three)\nisYesWrongProp = Unit"
                , Evaluates "decided (decEq (addition three four) seven)" "True"
                , Evaluates "decided (decEq (addition three four) four)" "False"
                , Evaluates "decided (decEqNat Zero (Succ Zero))" "False"
                , Evaluates "decided (decEq (Succ Zero) Zero)" "False"
                , Accepts "reflectBool :: Id Bool (not (not True)) True\nreflectBool = isTrueToId (not (not True)) Unit"
                , Rejects "reflectBoolFalse :: Id Bool (not True) True\nreflectBoolFalse = isTrueToId (not True) Unit"
                , Accepts "fromIdBool :: IsTrue (not False)\nfromIdBool = idToIsTrue (Refl Bool True)"
                ]
            , runGroup
                prelude
                "deriving"
                derivingSetup
                [ Evaluates "Red == Red" "True"
                , Evaluates "Red == Blue" "False"
                , Evaluates "Red /= Blue" "True"
                , Evaluates "compare Red Blue" "LT"
                , Evaluates "compare Blue Green" "GT"
                , Evaluates "compare Green Green" "EQ"
                , Evaluates "Green < Blue" "True"
                , Evaluates "Blue <= Red" "False"
                , Evaluates "Circle 3 < Rect 1 1" "True"
                , Evaluates "compare (Rect 1 2) (Rect 1 3)" "LT"
                , Evaluates "compare (Rect 2 0) (Rect 1 3)" "GT"
                , Evaluates "Rect 1 2 == Rect 1 2" "True"
                , Evaluates "Rect 1 2 == Circle 1" "False"
                , Evaluates "Node Leaf 1 Leaf == Node Leaf 1 Leaf" "True"
                , Evaluates "Node Leaf 1 Leaf == Node Leaf 2 Leaf" "False"
                , Evaluates "Node Leaf 1 (Node Leaf 2 Leaf) /= Node Leaf 1 Leaf" "True"
                , Evaluates "compare (Node Leaf 1 Leaf) Leaf" "GT"
                , Evaluates "compare (Node Leaf 1 (Node Leaf 5 Leaf)) (Node Leaf 1 (Node Leaf 7 Leaf))" "LT"
                , Evaluates "Node Leaf (Just 1) Leaf == Node Leaf (Just 1) Leaf" "True"
                , Evaluates "Wrap (Just Red) == Wrap Nothing" "False"
                , Evaluates "Tag Red (Succ Zero) == Tag Red (Succ Zero)" "True"
                , Evaluates "compare (Tag Red Zero) (Tag Green Zero)" "LT"
                , Evaluates "MkPoint 1 2 == MkPoint 1 2" "True"
                , Evaluates "MkPoint 1 2 == MkPoint 1 3" "False"
                , Evaluates "show Red == \"Red\"" "True"
                , Evaluates "show (Rect 1 (0 - 2)) == \"Rect 1 (-2)\"" "True"
                , Evaluates "show (Node Leaf (Just 3) Leaf) == \"Node Leaf (Just 3) Leaf\"" "True"
                , Evaluates "show (Node (Node Leaf 1 Leaf) 2 Leaf) == \"Node (Node Leaf 1 Leaf) 2 Leaf\"" "True"
                , Evaluates "show (Wrap (Just Red)) == \"Wrap (Just Red)\"" "True"
                , Evaluates "show (Tag Blue (Succ Zero)) == \"Tag Blue (Succ Zero)\"" "True"
                , Evaluates "show [Red, Blue] == \"[Red, Blue]\"" "True"
                , Evaluates "show (1 :+ 2) == \"1 :+ 2\"" "True"
                , Evaluates "show (Just (1 :+ 2)) == \"Just (1 :+ 2)\"" "True"
                , Evaluates "show (MkPoint 1 2) == \"MkPoint 1 2\"" "True"
                , Evaluates "show (Just 'x') == \"Just 'x'\"" "True"
                , Total "show (Node (Node Leaf 1 Leaf) 2 (Node Leaf 3 Leaf))"
                , Evaluates "Rose 1 (FCons (Rose 2 FNil) FNil) == Rose 1 (FCons (Rose 2 FNil) FNil)" "True"
                , Evaluates "Rose 1 (FCons (Rose 2 FNil) FNil) == Rose 1 (FCons (Rose 3 FNil) FNil)" "False"
                , Evaluates "show (Rose 1 (FCons (Rose 2 FNil) FNil)) == \"Rose 1 (FCons (Rose 2 FNil) FNil)\"" "True"
                , Accepts "reflRose :: Id (Rose Nat) sampleRose sampleRose\nreflRose = fromYes (decEq sampleRose (Rose Zero (FCons (Rose (Succ Zero) FNil) FNil))) Unit"
                , RejectsWith "falseRose :: Id (Rose Nat) sampleRose sampleRose\nfalseRose = fromYes (decEq sampleRose (Rose Zero FNil)) Unit" "VoidType"
                , Accepts "reflColor :: Id Color Red Red\nreflColor = fromYes (decEq Red Red) Unit"
                , Accepts "reflTree :: Id (Tree Nat) (Node Leaf (addition (Succ Zero) (Succ Zero)) Leaf) (Node Leaf (Succ (Succ Zero)) Leaf)\nreflTree = fromYes (decEq (Node Leaf (addition (Succ Zero) (Succ Zero)) Leaf) (Node Leaf (Succ (Succ Zero)) Leaf)) Unit"
                , Accepts "reflTagged :: Id Tagged (Tag Blue (addition (Succ Zero) Zero)) (Tag Blue (Succ Zero))\nreflTagged = fromYes (decEq (Tag Blue (addition (Succ Zero) Zero)) (Tag Blue (Succ Zero))) Unit"
                , Accepts "reflPoint :: Id NatPoint (MkNatPoint Zero (Succ Zero)) (MkNatPoint Zero (Succ Zero))\nreflPoint = fromYes (decEq (MkNatPoint Zero (Succ Zero)) (MkNatPoint Zero (Succ Zero))) Unit"
                , Accepts "reflPair :: Id (Pair Nat Bool) (pair Zero True) (pair Zero (not False))\nreflPair = fromYes (decEq (pair Zero True) (pair Zero (not False))) Unit"
                , Accepts "reflList :: Id (List (Maybe Nat)) someNats someNats\nreflList = fromYes (decEq someNats [Just Zero, Nothing]) Unit"
                , Accepts "refuteColor :: Id Color Red Blue -> Void\nrefuteColor = refutation (decEq Red Blue) Unit"
                , RejectsWith "falseColor :: Id Color Red Blue\nfalseColor = fromYes (decEq Red Blue) Unit" "VoidType"
                , RejectsWith "falseTree :: Id (Tree Nat) (Node Leaf Zero Leaf) (Node Leaf (Succ Zero) Leaf)\nfalseTree = fromYes (decEq (Node Leaf Zero Leaf) (Node Leaf (Succ Zero) Leaf)) Unit" "VoidType"
                , RejectsWith "falseShape :: Id (Tree Nat) Leaf (Node Leaf Zero Leaf)\nfalseShape = fromYes (decEq Leaf (Node Leaf Zero Leaf)) Unit" "VoidType"
                , RejectsWith "falseTagged :: Id Tagged (Tag Red Zero) (Tag Red (Succ Zero))\nfalseTagged = fromYes (decEq (Tag Red Zero) (Tag Red (Succ Zero))) Unit" "VoidType"
                , RejectsWith "data Vec (a :: Type) :: Nat -> Type where\n    VNil :: Vec a Zero\n    VCons :: {n :: Nat} -> a -> Vec a n -> Vec a (Succ n)\n  deriving (Eq)" "indexed family"
                , RejectsWith "data Only :: Type -> Type where\n    OnlyInt :: Int -> Only Int\n  deriving (Show)" "indexed family"
                , RejectsWith "data Fn = Fn (Int -> Int) deriving (Eq)" "function-typed field"
                , RejectsWith "data Fn2 a = Fn2 a (a -> Bool) deriving (DecEq)" "function-typed field"
                , RejectsWith "data NestedRose a = NestedRose a (List (NestedRose a)) deriving (Eq)" "nested recursive occurrence"
                , RejectsWith "data Odd = Odd deriving (Functor)" "only Eq, Ord, Show and DecEq can be derived"
                , RejectsWith "data Empty :: Type where {}\n  deriving (Eq)" "no constructors"
                , RejectsWith "record Dep :: Type where\n    constructor MkDep\n    size :: Nat\n    same :: Id Nat size size\n  deriving (Eq)" "depends on field size"
                , RejectsWith "data Sigma :: Type where\n    MkSigma :: (n :: Nat) -> Id Nat n n -> Sigma\n  deriving (Eq)" "later types depend on"
                , RejectsWith "data Widget = Widget\ndata Box = Box Widget deriving (Eq)" "NoInstanceFound"
                , RejectsWith "type Fun = Int -> Int\ndata Boxed = Boxed Fun deriving (Show)" "NoInstanceFound"
                , RejectsWith "data Unordered = Unordered deriving (Ord)" "NoInstanceFound"
                , RejectsWith "data Opaque = Opaque Int deriving (DecEq)" "NoInstanceFound"
                , Accepts "data Mixed = Mixed Nat deriving (Ord, Eq)\nmixedLt :: Bool\nmixedLt = Mixed Zero < Mixed (Succ Zero)"
                ]
            , runGroup
                prelude
                "operator constructors"
                operatorSetup
                [ Evaluates "streamSum (1 :> 2 :> 3 :> Done)" "6"
                , Evaluates "streamSum ((:>) 4 Done)" "4"
                , Evaluates "streamSum (foldr (:>) Done [1, 2, 3])" "6"
                , Evaluates "firstOf (7 :> Done)" "Just 7"
                , Evaluates "firstOf (Done :: Stream Int)" "(Nothing :: Maybe Int)"
                , Evaluates "productOf (6 :* 7)" "42"
                , Evaluates "treeSize (Leaf :^: (Leaf :^: Leaf))" "2"
                , Accepts "swapPair :: Pairing -> Pairing\nswapPair (a :* b) = b :* a"
                , Accepts "streamTail :: Stream a -> Stream a\nstreamTail Done = Done\nstreamTail ((:>) _ rest) = rest"
                , Rejects "badStream :: Stream Int\nbadStream = True :> Done"
                ]
            , runGroup
                prelude
                "operator sections"
                operatorSetup
                [ Evaluates "map (+ 1) [1, 2]" "([2, 3] :: List Int)"
                , Evaluates "map (2 *) [1, 2]" "([2, 4] :: List Int)"
                , Evaluates "map (10 -) [1, 2]" "([9, 8] :: List Int)"
                , Evaluates "map (/ 2) [10, 20]" "([5, 10] :: List Int)"
                , Evaluates "map (100 /) [10, 20]" "([10, 5] :: List Int)"
                , Evaluates "filter (/= 2) [1, 2, 3]" "([1, 3] :: List Int)"
                , Evaluates "map (: []) [1, 2]" "([[1], [2]] :: List (List Int))"
                , Evaluates "map (0 :) [[1], []]" "([[0, 1], [0]] :: List (List Int))"
                , Evaluates "(+ 1) 41" "42"
                , Evaluates "(- 1) + 3" "2"
                , RejectsExpression "map (- 1) [1, 2]"
                , Accepts "incAll :: [Int] -> [Int]\nincAll = map (+ 1)"
                , Accepts "halveAll :: [Int] -> [Int]\nhalveAll xs = map (/ 2) xs"
                , Evaluates "streamSum ((5 :>) ((:> Done) 6))" "11"
                ]
            , runGroup
                prelude
                "maximal munch operators"
                maximalMunchSetup
                [ Evaluates "1 <-> 2 <-> 3" "(1 - 2) - 3"
                , Evaluates "10 ->> 3 ->> 1" "10 - (3 - 1)"
                , Evaluates "snocSum (Empty ::> 1 ::> 2 ::> 3)" "6"
                , Evaluates "snocLast (Empty ::> 4 ::> 5)" "5"
                , Evaluates "map (<-> 1) [5]" "([4] :: List Int)"
                , Evaluates "(->>) 7 2" "5"
                , Evaluates "2 --> 3" "5"
                ]
            , runGroup
                prelude
                "cons fixity"
                ""
                [ Evaluates "1 : 2 : []" "[1, 2]"
                , Evaluates "length (1 : 2 : [3])" "3"
                , Evaluates "0 : [1] ++ [2]" "[0, 1, 2]"
                , Evaluates "1 + 1 : []" "[2]"
                , Evaluates "1 : [] == [1]" "True"
                , Accepts "consTwo :: Int -> List Int -> List Int\nconsTwo x xs = x : x : xs"
                , Accepts "firstTwo :: List Int -> Int\nfirstTwo (x : y : _) = x + y\nfirstTwo _ = 0"
                ]
            , runGroup
                prelude
                "prefix negation"
                ""
                [ Evaluates "-identity 3" "0 - 3"
                , Evaluates "(-identity 3)" "0 - 3"
                , Evaluates "- 1 + 3" "2"
                , Evaluates "- 2 * 3 + 1" "0 - 5"
                , Evaluates "10 - -2" "12"
                , Evaluates "(- 1)" "0 - 1"
                , Evaluates "(-1 +) 5" "4"
                , Accepts "negHead :: Int -> Int\nnegHead x = -identity x"
                , RejectsExpression "(-identity) 3"
                , Evaluates "-1.5 * 2.0" "0.0 - 3.0"
                , Evaluates "- 2.5 + 1.0" "0.0 - 1.5"
                ]
            , runGroup
                prelude
                "comma-separated fixity declarations"
                fixityListSetup
                [ Evaluates "10 +++ 3 +++ 2" "9"
                , Evaluates "2 *** 3 +++ 1" "4"
                , Evaluates "1 +++ 2 * 3" "0 - 5"
                , Accepts "infixl 7 <<<, >>>\n(<<<) :: Int -> Int -> Int\n(<<<) a b = a\n(>>>) :: Int -> Int -> Int\n(>>>) a b = b"
                , Rejects "infixl 7 <<<, >>> |||"
                ]
            , runGroup
                prelude
                "infix definitions"
                infixDefinitionSetup
                [ Evaluates "10 <-> 3 <-> 2" "5"
                , Evaluates "[1] +++ [2, 3]" "[1, 2, 3]"
                , Evaluates "Just 4 |> 0" "4"
                , Evaluates "Nothing |> 7" "7"
                , Evaluates "(<**>) 1 2 3" "7"
                , Evaluates "3 <=> 1" "1"
                , Evaluates "1 <=> 3" "0 - 1"
                , Evaluates "2 <=> 2" "0"
                , Evaluates "Red == Red" "True"
                , Evaluates "Red == Green" "False"
                , Evaluates "Red /= Green" "True"
                , Evaluates "localInfix 5" "4"
                , Rejects "x :> xs = xs"
                , Rejects "x : xs = xs"
                ]
            , runGroup
                prelude
                "clause pattern guards"
                clauseGuardSetup
                [ Evaluates "lookupDefault 0 (Just 5)" "5"
                , Evaluates "lookupDefault 3 Nothing" "3"
                , Evaluates "positiveJust (Just 4)" "4"
                , Evaluates "positiveJust (Just (0 - 4))" "0"
                , Evaluates "positiveJust Nothing" "0"
                , Evaluates "headOr 9 [1, 2]" "1"
                , Evaluates "headOr 9 []" "9"
                , Evaluates "case Just 3 of { Just x | x > 1, Just y <- Just (x * 2) -> y ; _ -> 0 }" "6"
                , Evaluates "case Just 1 of { Just x | x > 1, Just y <- Just (x * 2) -> y ; _ -> 0 }" "0"
                , Rejects "badGuard :: Maybe Int -> Int\nbadGuard m | Just v <- 5 = v\nbadGuard _ = 0"
                ]
            , runGroup
                prelude
                "case branch where"
                caseWhereSetup
                [ Evaluates "classify (Just 20)" "2"
                , Evaluates "classify (Just 3)" "1"
                , Evaluates "classify Nothing" "0"
                , Evaluates "doubled (Just 4)" "8"
                , Evaluates "doubled Nothing" "0"
                , Evaluates "case Just 3 of { Just v -> w where { w = v + 1 }; Nothing -> 0 }" "4"
                , Rejects "badWhere :: Maybe Int -> Int\nbadWhere m = case m of\n    Just v -> w\n      where w = True\n    Nothing -> 0"
                , Rejects "leaky :: Maybe Int -> Int\nleaky m = case m of\n    Just v -> w\n      where w = v\n    Nothing -> w"
                , Evaluates "equationWhere (Just 2)" "3"
                , Evaluates "equationWhere Nothing" "1"
                , Evaluates "nestedEquationWhere (Just (Just 4))" "14"
                , Evaluates "nestedEquationWhere (Just Nothing)" "10"
                , Rejects "branchOnly :: Maybe Int -> Int\nbranchOnly m = case m of\n    Just v -> v\n    Nothing -> 0\n    where k = v"
                ]
            , runGroup
                prelude
                "untyped implicit lambda binders"
                implicitLambdaSetup
                [ Evaluates "applyImplicit (\\{a} x -> x)" "3"
                , Evaluates "applyImplicit (\\{b} (x :: b) -> x)" "3"
                , Evaluates "applyImplicit (\\{_} x -> x)" "3"
                , Evaluates "((\\{a} x -> x) :: {a :: Type} -> a -> a) 4" "4"
                , Evaluates "useEq (\\{{d}} x -> x == x)" "True"
                , Evaluates "(\\{a} (x :: Int) -> x) {Int} 5" "5"
                , Rejects "notId :: Int\nnotId = applyImplicit (\\{a} x -> 3)"
                , Rejects "wrongVisibility :: Int\nwrongVisibility = applyExplicit (\\{a} x -> x)"
                ]
            , runGroup
                prelude
                "explicit implicit application"
                implicitSetup
                [ Accepts "kExplicit :: Type\nkExplicit = kImp {Nat} Zero"
                , Accepts "kInserted :: Type\nkInserted = kImp Zero"
                , Accepts "kSig :: (x :: Nat) -> kImp x -> Nat\nkSig x _ = x"
                , Accepts "kSigLambda :: (x :: Nat) -> kImp x -> Nat\nkSigLambda = \\x y -> x"
                , Accepts "kSigExplicit :: (x :: Nat) -> kImp {Nat} x -> Nat\nkSigExplicit x _ = x"
                , Accepts "pairExplicit :: Nat\npairExplicit = twoImp {Nat} {Bool} Zero True"
                , Accepts "pairPartial :: Nat\npairPartial = twoImp {Nat} Zero True"
                , Accepts "idNat :: Nat -> Nat\nidNat = identity {Nat}"
                , Accepts "justExplicit :: Maybe Nat\njustExplicit = Just {Nat} Zero"
                , Accepts "eqExplicit :: Bool\neqExplicit = (==) {Int} 1 2"
                , Accepts "qedExplicit :: Id Nat Zero Zero\nqedExplicit = qed {Nat} Zero"
                , Accepts "symExplicitArg :: Id Nat Zero Zero\nsymExplicitArg = symmetry {Nat} {Zero} {Zero} (Refl Nat Zero)"
                , Evaluates "kImp {Nat} Zero" "Nat"
                , Evaluates "twoImp {Nat} {Bool} (Succ Zero) False" "Succ Zero"
                , Evaluates "identity {Int} 5" "5"
                , Rejects "kWrongArg :: Type\nkWrongArg = kImp {Nat} True"
                , Rejects "kWrongSig :: (x :: Nat) -> kImp {Bool} x -> Nat\nkWrongSig x _ = x"
                , RejectsExpression "kImp {Nat} True"
                , RejectsExpression "explicitOnly {Nat}"
                , RejectsExpression "kImp {Nat} {Nat} Zero"
                , RejectsExpression "kImp Zero {Nat}"
                , RejectsExpression "Zero {Nat}"
                , RejectsExpression "Refl {Nat} Zero"
                ]
            , runGroup
                prelude
                "implicit lambda bodies"
                ""
                [ Accepts "idT :: {a :: Type} -> a -> a\nidT = \\{a :: Type} x -> x"
                , Accepts "idU :: {a :: Type} -> a -> a\nidU = \\{b} x -> x"
                , Accepts "idV :: {a :: Type} -> a -> a\nidV = \\x -> x"
                , Accepts "idW :: {a :: Type} -> a -> a\nidW = \\x -> (x :: a)"
                , Accepts "constT :: {a :: Type} -> a -> {b :: Type} -> b -> a\nconstT x = \\{b} y -> x"
                , Accepts "constU :: {a :: Type} -> a -> {b :: Type} -> b -> a\nconstU x = \\y -> x"
                , Accepts "eqT :: {a :: Type} -> Eq a => a -> a -> Bool\neqT = (==)"
                , Accepts "useIdT :: Int\nuseIdT = idLocal 3\n  where\n    idLocal :: {a :: Type} -> a -> a\n    idLocal = \\{a} x -> x"
                , Rejects "idBad :: {a :: Type} -> a -> a\nidBad = \\{a} {b} x -> x"
                , Rejects "idWrong :: {a :: Type} -> a -> a\nidWrong = \\{a} (x :: Int) -> x"
                ]
            , runGroup
                prelude
                "lambda binders over types"
                ""
                [ Evaluates "(\\a (x :: a) -> x) Int 3" "3"
                , Evaluates "(\\{a} (x :: a) -> x) {Int} 3" "3"
                , Accepts "applyTypeLambda :: Int\napplyTypeLambda = (\\a (x :: a) -> x) Int 3"
                , Accepts "applyImplicitTypeLambda :: Int\napplyImplicitTypeLambda = (\\{a} (x :: a) -> x) {Int} 3"
                , Accepts "typeLambda = \\a (x :: a) -> x\nuseTypeLambda :: Nat\nuseTypeLambda = typeLambda Nat Zero"
                , Rejects "viaLambda :: Type\nviaLambda = (\\a (x :: a) -> x) _ Type"
                , Rejects "viaImplicitLambda :: Type\nviaImplicitLambda = (\\{a} (x :: a) -> x) Type"
                , RejectsExpression "(\\a (x :: a) -> x) Type Type"
                , Rejects "typeInTypeLambda :: Type\ntypeInTypeLambda = (\\a -> a) Type"
                , Rejects "data Universe = MkUniverse Type"
                , Rejects "typeInType :: Type\ntypeInType = Type"
                ]
            , runGroup
                prelude
                "type-directed negation"
                negationSetup
                [ Accepts "negF :: Float -> Float\nnegF x = -x"
                , Evaluates "(\\(x :: Float) -> -x) 2.5" "0.0 - 2.5"
                , Evaluates "-(identity 2.5)" "0.0 - 2.5"
                , Evaluates "-identity 2.5 + 1.0" "0.0 - 1.5"
                , Evaluates "(-1 :: Float)" "0.0 - 1.0"
                , Evaluates "-1" "0 - 1"
                , Evaluates "(- 1)" "0 - 1"
                , Evaluates "-1.5 * 2.0" "0.0 - 3.0"
                , Evaluates "negate 3" "0 - 3"
                , Evaluates "negate 2.5" "0.0 - 2.5"
                , Evaluates "vecX (-(Vec 3 4))" "0 - 3"
                , Evaluates "vecY (negate (Vec 3 4))" "0 - 4"
                , Accepts "negV :: Vec -> Vec\nnegV v = -v"
                , Accepts "negAny :: Neg a => a -> a\nnegAny x = -x"
                , RejectsExpression "-True"
                , RejectsExpression "-'a'"
                , Rejects "negBad :: Bool -> Bool\nnegBad b = -b"
                ]
            , runGroup
                prelude
                "string alias operators"
                stringAliasSetup
                [ Evaluates "suffixed \"ab\"" "\"abx\""
                , Evaluates "prefixed \"ab\"" "\"xab\""
                , Evaluates "joined \"a\" \"b\"" "\"ab\""
                , Evaluates "sameString \"a\" \"a\"" "True"
                , Evaluates "sameString \"a\" \"b\"" "False"
                , Evaluates "scaled 2.0" "3.0"
                , Evaluates "show (Just 1)" "\"Just 1\""
                , Evaluates "show 'c'" "\"'c'\""
                , Evaluates "show [Just (Succ Zero)]" "\"[Just (Succ Zero)]\""
                , Evaluates "show (Pair 1 (Left True :: Either Bool Int))" "\"Pair 1 (Left True)\""
                , Rejects "badAppend :: String -> String\nbadAppend s = s ++ [1]"
                ]
            , runGroup
                prelude
                "constructor-named types in signatures"
                "data P2 = P2 Nat Nat\ndata Wrap (p :: P2) = Wrap\ndata Tag (a :: Type) (x :: a) = Tag"
                [ Accepts "inj :: (x y :: Nat) -> Id P2 (P2 x y) (P2 x y) -> Id Nat x x\ninj x y _ = Refl"
                , Accepts "pairRefl :: (x y :: Nat) -> Id (Pair Nat Nat) (Pair x y) (Pair x y)\npairRefl x y = Refl"
                , Accepts "unitRefl :: Id Unit Unit Unit\nunitRefl = Refl"
                , Accepts "firstOf :: P2 -> Nat\nfirstOf (P2 x _) = x"
                , Accepts "pairFirst :: Pair Nat Bool -> Nat\npairFirst (Pair n _) = n"
                , Accepts "maybeP2 :: Maybe P2 -> Id (Maybe P2) (Just (P2 Zero Zero)) (Just (P2 Zero Zero))\nmaybeP2 _ = Refl"
                , Rejects "partialP2 :: (x :: Nat) -> Id P2 (P2 x) (P2 x x)\npartialP2 x = Refl"
                , Rejects "typeAsValue :: Id P2 P2 P2\ntypeAsValue = Refl"
                , Rejects "wrongP2 :: Id P2 (P2 Zero Zero) (P2 Zero (Succ Zero))\nwrongP2 = Refl"
                , -- a constructor-shaped type takes each argument according to its
                  -- parameter type.
                  Accepts "wrapP2 :: (x y :: Nat) -> Wrap (P2 x y)\nwrapP2 x y = Wrap"
                , Accepts "maybeWrap :: (x y :: Nat) -> Maybe (Wrap (P2 x y))\nmaybeWrap x y = Just Wrap"
                , Accepts "listWrap :: List (Wrap (P2 Zero Zero))\nlistWrap = [Wrap]"
                , Accepts "pairWrap :: (Wrap (P2 Zero Zero), Pair (Wrap (P2 Zero Zero)) Nat)\npairWrap = (Wrap, Pair Wrap Zero)"
                , Accepts "tagP2 :: (x y :: Nat) -> Tag P2 (P2 x y)\ntagP2 x y = Tag"
                , Accepts "tagPair :: Tag (Pair Nat Nat) (Pair Zero Zero)\ntagPair = Tag"
                , Rejects "wrapType :: Wrap P2\nwrapType = Wrap"
                , Rejects "tagWrong :: Tag P2 P2\ntagWrong = Tag"
                ]
            , runGroup
                prelude
                "list literals in signatures"
                ""
                [ Accepts "twoMaybes :: Id (List (Maybe Nat)) [Just Zero, Nothing] [Just Zero, Nothing]\ntwoMaybes = Refl"
                , Accepts "oneNat :: Id (List Nat) [Zero] [Zero]\noneNat = Refl"
                , Accepts "noNats :: Id (List Nat) [] []\nnoNats = Refl"
                , Accepts "listOfLists :: Id [[Nat]] [[Zero], []] [[Zero], []]\nlistOfLists = Refl"
                , Accepts "maybeList :: Maybe [Nat] -> [[Nat]]\nmaybeList _ = []"
                , Accepts "pairList :: Pair [Nat] Bool -> [Nat]\npairList (Pair xs _) = xs"
                , Accepts "annotatedList :: Int\nannotatedList = length ([] :: [Int])"
                , Rejects "wrongList :: Id (List Nat) [Zero] [Succ Zero]\nwrongList = Refl"
                , Rejects "wrongLength :: Id (List Nat) [Zero, Zero] [Zero]\nwrongLength = Refl"
                ]
            , runGroup
                prelude
                "indented leftover tokens"
                ""
                [ RejectsWith "infixr 5 +++ ???" "posColumn = 14"
                , RejectsWith "infixl 6 <+>\n  ???" "posLine = 2, posColumn = 3"
                , RejectsWith "leftover :: Int\nleftover = 1\n  ]" "posLine = 3, posColumn = 3"
                , Accepts "infixr 5 +++, ***\n(+++) :: Int -> Int -> Int\n(+++) a b = a\n(***) :: Int -> Int -> Int\n(***) a b = b"
                , Accepts "spread :: Int\nspread = identity\n  3"
                ]
            , runGroup
                prelude
                "instance self-reference"
                selfInstanceSetup
                [ Evaluates "Red /= Green" "True"
                , Evaluates "Red /= Red" "False"
                , Evaluates "LCons 1 (LCons 2 LNil) == LCons 1 (LCons 2 LNil)" "True"
                , Evaluates "LCons 1 (LCons 2 LNil) /= LCons 1 (LCons 3 LNil)" "True"
                , Evaluates "LCons 1 LNil == LNil" "False"
                , RejectsWith "data Loop = Loop\ninstance Eq Loop where\n    a == b = a == b\n    a /= b = not (a == b)" "NonTerminating"
                , RejectsWith "data Ping = Ping\ninstance Eq Ping where\n    a == b = not (a /= b)\n    a /= b = not (a == b)" "NonTerminating"
                , RejectsWith "data Wrap a = Wrap a\ninstance Eq a => Eq (Wrap a) where\n    Wrap x == Wrap y = Wrap x == Wrap y\n    a /= b = False" "NonTerminating"
                , RejectsWith "data Dup = Dup\ninstance Eq Dup where\n    _ == _ = True\n    _ /= _ = False\ninstance Eq Dup where\n    _ == _ = True\n    _ /= _ = False" "AmbiguousInstance"
                ]
            , runGroup
                prelude
                "modulo and parity"
                modSetup
                [ Evaluates "10 % 3" "1"
                , Evaluates "(%) 10 3" "1"
                , Evaluates "1 + 10 % 3 * 2" "3"
                , Evaluates "10 % 7 % 2" "1"
                , Evaluates "(-7) % 3" "2"
                , Evaluates "7 % (-3)" "-2"
                , Evaluates "intMod 10 3" "1"
                , Evaluates "div (-7) 3" "-3"
                , Evaluates "mod (-7) 3" "2"
                , Evaluates "divMod 7 3" "Pair 2 1"
                , Evaluates "divMod (-7) 3" "Pair (-3) 2"
                , Evaluates "quot 7 3" "2"
                , Evaluates "rem 7 3" "1"
                , Evaluates "quot (-7) 3" "-2"
                , Evaluates "rem (-7) 3" "-1"
                , Evaluates "quot 7 (-3)" "-2"
                , Evaluates "rem 7 (-3)" "1"
                , Evaluates "quot (-7) (-3)" "2"
                , Evaluates "rem (-7) (-3)" "-1"
                , Evaluates "quot (-6) 3" "-2"
                , Evaluates "rem (-6) 3" "0"
                , Evaluates "quotRem (-7) 3" "Pair (-2) (-1)"
                , Evaluates "even 0" "True"
                , Evaluates "even 4" "True"
                , Evaluates "even (-6)" "True"
                , Evaluates "even 3" "False"
                , Evaluates "odd 3" "True"
                , Evaluates "odd (-5)" "True"
                , Evaluates "odd 0" "False"
                , Evaluates "odd 4" "False"
                , Evaluates "natEven Zero" "True"
                , Evaluates "natEven (Succ Zero)" "False"
                , Evaluates "natEven (Succ (Succ Zero))" "True"
                , Evaluates "natEven (Succ (Succ (Succ Zero)))" "False"
                , Evaluates "natOdd Zero" "False"
                , Evaluates "natOdd (Succ Zero)" "True"
                , Evaluates "natOdd (Succ (Succ Zero))" "False"
                , Evaluates "natOdd (Succ (Succ (Succ Zero)))" "True"
                , Evaluates "unWrap (Wrap 10 % Wrap 3)" "1"
                , Evaluates "unWrap (polyMod (Wrap 10) (Wrap 4))" "2"
                , Evaluates "polyMod 10 4" "2"
                , Total "7 % 0"
                , Total "mod 7 0"
                , Total "quot 7 0"
                , Total "rem 7 0"
                ]
            , runGroup
                prelude
                "partial inhabitation witnesses"
                lazyNatSetup
                [ RejectsWith "partial bad :: Void\nbad = bad" "MissingPartialWitness"
                , RejectsWith "partial badPoly :: a -> b\nbadPoly x = badPoly x" "MissingPartialWitness"
                , RejectsWith "partial badDep :: (n :: Nat) -> Void\nbadDep n = badDep n" "MissingPartialWitness"
                , Rejects "partial polyLoop x = polyLoop x\nuseVoid :: Void\nuseVoid = polyLoop Unit"
                , RejectsWith "partialInWhere :: Int -> Int\npartialInWhere x = badWhere\n  where\n    partial badWhere :: Void\n    badWhere = badWhere" "MissingPartialWitness"
                , Rejects "data PVec (a :: Type) :: Nat -> Type where\n  PVNil :: PVec a Zero\npartial depN :: Nat\ndepN = case depV of { PVNil -> Zero }\npartial depV :: PVec Nat depN\ndepV = depV"
                , RejectsWith "partial depN :: Nat\ndepN = case depV of { Refl -> Zero }\npartial depV :: Id Nat depN depN\ndepV = Refl Nat depN" "DependentMutualPartial"
                , Accepts "partial okId :: a -> a\nokId x = okId x"
                , Accepts "partial okDep :: (n :: Nat) -> List Nat\nokDep n = okDep n"
                , Evaluates "hasAtLeast Zero (nonstandard unit)" "True"
                , Evaluates "hasAtLeast (Succ Zero) (nonstandard unit)" "True"
                , Evaluates "hasAtLeast (Succ (Succ (Succ Zero))) (nonstandard unit)" "True"
                ]
            , runGroup
                prelude
                "byRun decide-by-running"
                byRunSetup
                [ Accepts "has3 :: Id Bool (hasAtLeast (Succ (Succ (Succ Zero))) (nonstandard unit)) True\nhas3 = byRun (hasAtLeast (Succ (Succ (Succ Zero))) (nonstandard unit))"
                , Accepts "arithByRun :: Id Bool (2 + 2 == 4) True\narithByRun = byRun (2 + 2 == 4)"
                , Accepts "foldByRun :: Id Bool (primIntFold 5 0 (\\i acc -> i + acc) == 10) True\nfoldByRun = byRun (primIntFold 5 0 (\\i acc -> i + acc) == 10)"
                , Accepts "insideFn :: Nat -> Id Bool (2 + 2 == 4) True\ninsideFn _ = byRun (2 + 2 == 4)"
                , RejectsWith "badFalse :: Id Bool False True\nbadFalse = byRun False" "ByRunDidNotReturnTrue"
                , RejectsWith "badOpen :: (x :: Bool) -> Id Bool x True\nbadOpen x = byRun x" "ByRunNotClosed"
                , RejectsWith "partial badSelf :: Unit -> LazyNat\nbadSelf u = case byRun (hasAtLeast Zero (badSelf unit)) of { Refl -> LZ }" "ByRunUnstratified"
                , RejectsWith "badLoop :: Id Bool (loopBool unit) True\nbadLoop = byRun (loopBool unit)" "ByRunStepLimitExceeded"
                , RejectsWith "badIO :: Id Bool (let act = primIOPutStrLn \"hi\" in True) True\nbadIO = byRun (let act = primIOPutStrLn \"hi\" in True)" "ByRunImpure"
                , RejectsWith "badIOHelper :: Id Bool (ioHelper unit) True\nbadIOHelper = byRun (ioHelper unit)" "ByRunImpure"
                , Accepts "reflByRun :: Id (Id Bool True True) (byRun True) (Refl Bool True)\nreflByRun = Refl"
                , RejectsWith "badReflByRunNonDefEq :: Id Bool (hasAtLeast (Succ (Succ (Succ Zero))) (nonstandard unit)) True\nbadReflByRunNonDefEq = Refl" "TypeMismatch"
                , Evaluates "case ([] :: String) of { \"\" -> 1; _ -> 0 }" "1"
                , Evaluates "case ('a' : []) of { \"a\" -> 1; _ -> 0 }" "1"
                , Evaluates "primStringSlice \"abc\" 100000000000000000000" "\"\""
                , Accepts "sliceClamp :: Id Bool (primStringSlice \"abc\" 100000000000000000000 == \"\") True\nsliceClamp = byRun (primStringSlice \"abc\" 100000000000000000000 == \"\")"
                , Accepts "emptyStringByRun :: Id Bool (case ([] :: String) of { \"\" -> True; _ -> False }) True\nemptyStringByRun = byRun (case ([] :: String) of { \"\" -> True; _ -> False })"
                , RejectsWith "badWhereByRun :: Nat -> Id Bool True True\nbadWhereByRun _ = byRun flag\n  where\n    flag :: Bool\n    flag = True" "ByRunNotClosed"
                , RejectsWith "badWhereByRunTrans :: Nat -> Id Bool True True\nbadWhereByRunTrans x = byRun helper\n  where\n    helper :: Bool\n    helper = x == x" "ByRunNotClosed"
                , Accepts "partialLoopGuard :: Nat\npartialLoopGuard = case True of\n  b | loopBool -> Zero\n    where\n      partial loopBool :: Bool\n      loopBool = loopBool\n  _ -> Succ Zero"
                , Accepts "partialLoopNbE :: Id Bool (case True of { b | loopBool -> True where { partial loopBool = loopBool }; _ -> False }) (case True of { b | loopBool -> True where { partial loopBool = loopBool }; _ -> False })\npartialLoopNbE = Refl"
                ]
            , runGroup
                emptyContext
                "byRun erased Refl endpoints"
                ( Text.unlines
                    [ "data Bool = False | True"
                    , "reflValCase :: Id Bool x y -> Bool"
                    , "reflValCase prf = case prf of { Refl _ endpoint -> endpoint }"
                    , "reflValClause :: Id Bool x y -> Bool"
                    , "reflValClause (Refl _ endpoint) = endpoint"
                    , "flip :: Bool -> Bool"
                    , "flip b = case b of { True -> False; _ -> True }"
                    , "reflValIsLeft :: {x y :: Bool} -> (p :: Id Bool x y) -> Id Bool (reflValCase p) x"
                    , "reflValIsLeft p = case p of { Refl -> Refl }"
                    , "flipCong :: {a b :: Bool} -> Id Bool a b -> Id Bool (flip a) (flip b)"
                    , "flipCong p = case p of { Refl -> Refl }"
                    , "trans :: {a b c :: Bool} -> Id Bool a b -> Id Bool b c -> Id Bool a c"
                    , "trans p q = case q of { Refl -> p }"
                    , "sym :: {a b :: Bool} -> Id Bool a b -> Id Bool b a"
                    , "sym p = case p of { Refl -> Refl }"
                    ]
                )
                [ RejectsWith
                    "badCase :: Id Bool (flip (reflValCase (byRun True))) True\nbadCase = byRun (flip (reflValCase (byRun True)))"
                    "ByRunDidNotReturnTrue"
                , RejectsWith
                    "badClause :: Id Bool (flip (reflValClause (byRun True))) True\nbadClause = byRun (flip (reflValClause (byRun True)))"
                    "ByRunDidNotReturnTrue"
                , RejectsWith
                    ( Text.unlines
                        [ "bad :: Id Bool (flip (reflValCase (byRun True))) True"
                        , "bad = byRun (flip (reflValCase (byRun True)))"
                        , "falseIsTrue :: Id Bool False True"
                        , "falseIsTrue = trans (sym (flipCong (reflValIsLeft (byRun True)))) bad"
                        , "boom :: Void"
                        , "boom = case falseIsTrue of {}"
                        ]
                    )
                    "ByRunDidNotReturnTrue"
                , RejectsWith
                    "badExhaustive :: Id Bool (flip (reflValCase (byRun True))) True\nbadExhaustive = byRun (case reflValCase (byRun True) of { True -> False; False -> True })"
                    "ByRunDidNotReturnTrue"
                , Accepts "explicitReflByRun :: Id Bool (reflValCase (Refl Bool True)) True\nexplicitReflByRun = byRun (reflValCase (Refl Bool True))"
                , Accepts "nonBindingReflByRun :: Id Bool (case Refl Bool True of { Refl -> True }) True\nnonBindingReflByRun = byRun (case Refl Bool True of { Refl -> True })"
                , Accepts "ignoredTypeArgument :: {a :: Type} -> a -> Bool\nignoredTypeArgument _ = True\nignoredImplicitByRun :: Id Bool (ignoredTypeArgument True) True\nignoredImplicitByRun = byRun (ignoredTypeArgument True)"
                , Accepts "nestedReflByRun :: Id Bool (reflValCase (byRun True)) True\nnestedReflByRun = byRun (reflValCase (byRun True))"
                ]
            , runGroup
                prelude
                "batch 3 isolation, pattern check & universes"
                batch3Setup
                [ Accepts "okShadow :: fn Zero Zero\nokShadow = Zero"
                , Rejects "badShadow :: Id Type (fn Zero Zero) Void\nbadShadow = Refl"
                , Rejects "badLetUnbound :: Nat\nbadLetUnbound = let g = \\n -> Succ (g n) in g Zero"
                , Accepts "letShadow :: Id Nat (let f = \\n -> Succ (f n) in f Zero) (Succ Zero)\nletShadow = Refl"
                , Evaluates "let f = \\n -> Succ (f n) in f Zero" "Succ Zero"
                , RejectsWith "badPolyBig :: Big -> Big\nbadPolyBig = poly fnBig" "UniverseInconsistency"
                , RejectsWith "badLitPat :: Maybe Bool -> Bool\nbadLitPat x = case x of { Just 42 -> True; _ -> False }" "TypeMismatch"
                , Accepts "patVarId :: Bool -> Bool\npatVarId b = case b of { b -> b }"
                , Evaluates "case True of { b -> b }" "True"
                , RejectsWith "badShadowOtherwise :: Bool -> Nat\nbadShadowOtherwise b = case b of\n  True | otherwise -> Zero where { otherwise = False }\n  False -> Succ Zero" "NonExhaustivePatternMatch"
                , Evaluates "shadowOtherwiseFallback True" "Succ Zero"
                , Evaluates "shadowClauseOtherwise True" "Succ Zero"
                , Rejects "badDepRefl :: Id Dep (MkDep {Zero}) (MkDep {Succ Zero}) -> Nat\nbadDepRefl p = case p of { Refl -> Zero }"
                , Accepts "absurdDep :: Id Dep (MkDep {Zero}) (MkDep {Succ Zero}) -> Void\nabsurdDep p = case p of {}"
                , Accepts "teleCapture :: (x :: Nat) -> (y :: Nat) -> (p :: Id Nat x y) -> Id Nat x y\nteleCapture y _ p = p"
                , Rejects "badTeleCapture :: (x :: Nat) -> (y :: Nat) -> (p :: Id Nat x y) -> Id Nat x x\nbadTeleCapture y _ p = p"
                ]
            , runGroup
                emptyContext
                "fake Inhabited witness rejection"
                ""
                [ RejectsWith
                    "data Unit = Unit\nrecord Inhabited (a :: Type) :: Type where\n    default :: Unit\ninstance Inhabited Void where\n    default = Unit\npartial bad :: Void\nbad = bad"
                    "MissingPartialWitness"
                ]
            ]
    filterModule <- Module.loadModule "filter.amb"
    selective <- loadFixture "Selective.amb"
    selectiveBad <- loadFixture "SelectiveBad.amb"
    selectiveComma <- loadFixture "SelectiveComma.amb"
    selectiveEmpty <- loadFixture "SelectiveEmpty.amb"
    hiding <- loadFixture "Hiding.amb"
    hidingBad <- loadFixture "HidingBad.amb"
    qualified <- loadFixture "Qualified.amb"
    broken <- loadFixture "Broken.amb"
    let unsolvedPath = "test/fixtures/UnsolvedGoals.amb"
    unsolvedWithGoals <- Module.loadModuleWithGoals emptyContext unsolvedPath
    unsolvedStrict <- Module.loadModule unsolvedPath
    unsolvedRendered <- either (renderModuleErrorWithSource unsolvedPath) (const (pure Text.empty)) unsolvedStrict
    badSyntax <- loadFixture "BadSyntax.amb"
    rightOpsUser <- loadFixture "RightOpsUser.amb"
    rightOpsSelective <- loadFixture "RightOpsSelective.amb"
    rightOpsSelectiveComma <- loadFixture "RightOpsSelectiveComma.amb"
    rightOpsHiding <- loadFixture "RightOpsHiding.amb"
    rightOpsQualified <- loadFixture "RightOpsQualified.amb"
    rightOpsQualifiedUse <- loadFixture "RightOpsQualifiedUse.amb"
    rightOpsQualifiedClash <- loadFixture "RightOpsQualifiedClash.amb"
    preludeChain <- loadFixture "PreludeChain.amb"
    sysTmp <- getTemporaryDirectory
    let conflictDir = sysTmp ++ "/ambiguos-batch3-module-tests"
    (conflictRes, originsRes, hidingConflictRes, twinRes, diamondRes, canonicalRes, hiddenQualifiedRes, overlapInstRes) <-
        Exception.bracket
            (removePathForcibly conflictDir >> createDirectoryIfMissing True conflictDir >> pure conflictDir)
            removePathForcibly
            ( \dir -> do
                TextIO.writeFile (dir ++ "/ModA.amb") "import prelude\nflag :: Bool\nflag = False\n"
                TextIO.writeFile (dir ++ "/ModB.amb") "import prelude\nflag :: Bool\nflag = True\n"
                TextIO.writeFile (dir ++ "/MainConflict.amb") "import prelude\nimport qualified ModA as A\nimport qualified ModB as B\np :: Id Bool B.flag True\np = byRun B.flag\nboth :: Bool\nboth = A.flag || B.flag\n"
                TextIO.writeFile (dir ++ "/OneA.amb") "import prelude\nflagA :: Bool\nflagA = False\n"
                TextIO.writeFile (dir ++ "/OneB.amb") "import prelude\nflagB :: Bool\nflagB = True\n"
                TextIO.writeFile (dir ++ "/MainOrigins.amb") "import prelude\nimport qualified OneA as A\nimport qualified OneB as B\np :: Id Bool B.flagB True\np = byRun B.flagB\nboth :: Bool\nboth = A.flagA || B.flagB\n"
                TextIO.writeFile (dir ++ "/MainHidingConflict.amb") "import ModA hiding (flag)\nimport ModB\nx :: Bool\nx = flag\n"
                TextIO.writeFile (dir ++ "/TwinA.amb") "import prelude\nsame :: Int\nsame = 4\n"
                TextIO.writeFile (dir ++ "/TwinB.amb") "import prelude\nsame :: Int\nsame = 4\n"
                TextIO.writeFile (dir ++ "/MainTwin.amb") "import TwinA\nimport TwinB\n"
                TextIO.writeFile (dir ++ "/DiaA.amb") "import prelude\naVal :: Nat\naVal = Succ Zero\n"
                TextIO.writeFile (dir ++ "/DiaB.amb") "import prelude\nbVal :: Nat\nbVal = Succ (Succ Zero)\n"
                createFileLink (dir ++ "/DiaA.amb") (dir ++ "/AliasDia.amb")
                TextIO.writeFile (dir ++ "/MainDiamond.amb") "import DiaA\nimport DiaB\nsumDia :: Nat\nsumDia = addition aVal bVal\n"
                TextIO.writeFile (dir ++ "/MainCanonical.amb") "import prelude\nimport DiaA\nimport AliasDia\nsumPath :: Nat\nsumPath = aVal\n"
                TextIO.writeFile (dir ++ "/MainHiddenQualified.amb") "import prelude\nimport qualified DiaA as A\nimport DiaA hiding (aVal)\np :: Id Nat A.aVal (Succ Zero)\np = Refl\n"
                TextIO.writeFile (dir ++ "/Box.amb") "import prelude\ndata Box (a :: Type) = MkBox a\n"
                TextIO.writeFile (dir ++ "/InstA.amb") "import prelude\nimport Box\ninstance Eq a => Eq (Box a) where\n    MkBox x == MkBox y = x == y\n    MkBox x /= MkBox y = x /= y\n"
                TextIO.writeFile (dir ++ "/InstB.amb") "import prelude\nimport Box\ninstance Eq (Box Int) where\n    MkBox x == MkBox y = x == y\n    MkBox x /= MkBox y = x /= y\n"
                TextIO.writeFile (dir ++ "/MainOverlap.amb") "import InstA\nimport InstB\n"
                c1 <- Module.loadModule (dir ++ "/MainConflict.amb")
                o2 <- Module.loadModule (dir ++ "/MainOrigins.amb")
                c2 <- Module.loadModule (dir ++ "/MainHidingConflict.amb")
                t1 <- Module.loadModule (dir ++ "/MainTwin.amb")
                d1 <- Module.loadModule (dir ++ "/MainDiamond.amb")
                c3 <- Module.loadModule (dir ++ "/MainCanonical.amb")
                h1 <- Module.loadModule (dir ++ "/MainHiddenQualified.amb")
                o1 <- Module.loadModule (dir ++ "/MainOverlap.amb")
                pure (c1, o2, c2, t1, d1, c3, h1, o1)
            )
    preservedContext <- case tryDefine prelude "kept :: Int\nkept = 7" of
        Left _ -> pure Nothing
        Right ctx -> either (const Nothing) Just <$> Module.loadModuleWithContext ctx "test/fixtures/Selective.amb"
    filterFailures <- case filterModule of
        Left err -> pure ["filter.amb load failed before evaluation: " ++ show err]
        Right ctx ->
            runGroup
                ctx
                "filter"
                ""
                [ Evaluates "keepEven [1, 2, 3, 4]" "([2, 4] :: List Int)"
                , Evaluates "fst (partition [1, 2, 3, 4])" "([2, 4] :: List Int)"
                , Evaluates "count isEven [1, 2, 3, 4]" "2"
                , Evaluates "takeWhileP (\\x -> x < 4) [1, 2, 3, 4]" "([1, 2, 3] :: List Int)"
                , Evaluates "dropWhileP (\\x -> x < 3) [1, 2, 3, 4]" "([3, 4] :: List Int)"
                ]
    fixityFailures <-
        concat
            <$> sequence
                [ fixtureGroup "imported infixr fixity" rightOpsUser [Evaluates "depth three" "3", Evaluates "depth (4 <+> 5 <+> Empty)" "2"]
                , fixtureGroup "selective import keeps listed fixity" rightOpsSelective [Evaluates "depth two" "2"]
                , fixtureGroup "multi-line comma import list keeps listed fixity" rightOpsSelectiveComma [Evaluates "depth two" "2"]
                , fixtureGroup "comma-separated selective import" selectiveComma [Evaluates "useBoth" "3"]
                , fixtureGroup
                    "qualified data type, constructors and operators"
                    rightOpsQualifiedUse
                    [ Evaluates "pushed" "R.Push 1 R.Empty"
                    , Evaluates "R.depth pushed" "1"
                    , Evaluates "nestedDepth" "2"
                    , Evaluates "infixDepth" "3"
                    , Evaluates "prefixDepth" "1"
                    , Evaluates "top (R.Push 7 R.Empty)" "7"
                    , Evaluates "top pushed" "1"
                    , Evaluates "R.depth (pushTwice 4 pushed)" "3"
                    , Evaluates "top (5 R.<+> 6 R.<+> R.Empty)" "5"
                    , Evaluates "(case pushed of { R.Empty -> 0; R.Push x _ -> x + 10 })" "11"
                    , Accepts "typed :: R.Stack -> R.Stack\ntyped s = R.Push 0 s"
                    , Accepts "viaLocal :: Int -> Int\nviaLocal depth = R.depth (R.Push depth R.Empty)"
                    , RejectsExpression "depth pushed"
                    , RejectsExpression "(Empty :: R.Stack)"
                    , RejectsExpression "Push 1 R.Empty"
                    , Rejects "bare :: Stack\nbare = R.Empty"
                    , RejectsExpression "1 <+> R.Empty"
                    ]
                , fixtureGroup "prelude chain without restated fixity" preludeChain [Accepts "chainOne :: Id Nat (addition Zero (Succ Zero)) (Succ Zero)\nchainOne = addition Zero (Succ Zero) ==<> Succ Zero ==< Refl >== qed (Succ Zero)"]
                ]
    let validatesInCore ctx = case CoreLower.lowerCheckedContext ctx of
            Left _ -> False
            Right env -> isRight (CoreValidate.validateGlobalEnv env)
        letInstCoreOk = case tryDefine prelude "g :: {{Eq Int}} -> Int -> Int -> Bool\ng = let dummy = 1 in (==)" of
            Left _ -> False
            Right ctx -> validatesInCore ctx
        rightOpsQualifiedCoreOk = case rightOpsQualifiedUse of
            Left _ -> False
            Right ctx -> validatesInCore ctx
        qualifiedValuesKeepOrigins = case originsRes of
            Right context ->
                case (tryEval context "A.flagA", tryEval context "B.flagB", tryEval context "both") of
                    (Right (VCon (Identifier "False") []), Right (VCon (Identifier "True") []), Right (VCon (Identifier "True") [])) -> True
                    _ -> False
            Left _ -> False
    let star = parseRegex "a**"
        quoteJson = fmap (exportDFAToJSON . compileNFAToDFA . compileRegexToNFA) (parseRegex "\"")
        slashJson = fmap (exportDFAToJSON . compileNFAToDFA . compileRegexToNFA) (parseRegex "\\\\")
        direct =
            ["selective import loads: " ++ show selective | isLeft selective]
                ++ ["selective import hides unlisted names" | isRight selectiveBad]
                ++ ["comma-separated selective import loads: " ++ show selectiveComma | isLeft selectiveComma]
                ++ ["empty selective import list imports nothing" | isRight selectiveEmpty]
                ++ ["hiding import loads: " ++ show hiding | isLeft hiding]
                ++ ["hiding import rejects a hidden top-level rebinding" | not (isModuleTypeError rightOpsHiding)]
                ++ ["qualified import rejects a canonical top-level rebinding" | not (isModuleTypeError rightOpsQualified)]
                ++ ["hiding import hides listed names" | isRight hidingBad]
                ++ ["qualified import with alias loads: " ++ show qualified | isLeft qualified]
                ++ ["redefining a qualified-only data type is rejected as a clash" | not (isModuleTypeError rightOpsQualifiedClash)]
                ++ ["module type errors keep their diagnostic" | not (isModuleTypeError broken)]
                ++ ["loadModuleWithGoals still reports goals" | not (case unsolvedWithGoals of Right (_, _ : _) -> True; _ -> False)]
                ++ ["loadModule rejects unsolved goals" | not (case unsolvedStrict of Left (Module.ModuleUnsolvedGoals path (_ : _)) -> path == unsolvedPath; _ -> False)]
                ++ ["unsolved goals render with path and expected type" | not (all (`Text.isInfixOf` unsolvedRendered) [Text.pack unsolvedPath, "unsolved goal", "Expected:", "Int"])]
                ++ ["syntax errors are reported as ModuleParseError" | not (isModuleParseError badSyntax)]
                ++ ["loadModuleWithContext retains existing definitions" | not (maybe False (Map.member (Identifier "kept") . contextTypes) preservedContext)]
                ++ ["filter.amb loads: " ++ show filterModule | isLeft filterModule]
                ++ ["chained regex stars parse" | isLeft star]
                ++ ["trailing alternation is rejected" | isRight (parseRegex "a|")]
                ++ ["leading alternation is rejected" | isRight (parseRegex "|a")]
                ++ ["JSON export escapes double quotes" | not (either (const False) (Text.isInfixOf "\\\"") quoteJson)]
                ++ ["JSON export escapes backslashes" | not (either (const False) (Text.isInfixOf "\\\\") slashJson)]
                ++ ["cyclic strict universe constraints are rejected" | isRight (checkConstraints [ULt (UVar 0) (UVar 1), ULt (UVar 1) (UVar 0)])]
                ++ ["cyclic non-strict universe constraints are accepted" | isLeft (checkConstraints [ULeq (UVar 0) (UVar 1), ULeq (UVar 1) (UVar 0)])]
                ++ ["satisfiable universe chains are accepted" | isLeft (checkConstraints [ULt (UFixed 2) (UVar 0), ULt (UVar 0) (UVar 1)])]
                ++ ["universe variables bounded above and below inconsistently are rejected" | isRight (checkConstraints [ULt (UFixed 5) (UVar 0), ULeq (UVar 0) (UFixed 4)])]
                ++ ["universe variable strictly below base Type is rejected" | isRight (checkConstraints [ULt (UVar 0) TypeLevel])]
                ++ ["fixed level above RHS UMax is rejected" | isRight (checkConstraints [ULeq (UFixed 3) (UMax (UFixed 2) TypeLevel)])]
                ++ ["fixed level within RHS UMax is accepted" | isLeft (checkConstraints [ULeq (UFixed 2) (UMax TypeLevel (UFixed 2))])]
                ++ [ "declaring data Void is rejected with ReservedDataTypeName"
                   | case checkDataDeclaration emptyContext (Identifier "Void") [] (Universe TypeLevel) [(Identifier "FakeVoid", VoidType)] of
                        Left diag -> diagError diag /= ReservedDataTypeName (Identifier "Void")
                        Right _ -> True
                   ]
                ++ [ "prelude contains no unsolved metavariables"
                   | not (all (null . orderedMetaIds) (Map.elems (contextTypes prelude)) && all (null . orderedMetaIds) (Map.elems (contextValues prelude)))
                   ]
                ++ ["let-wrapped Instance elaborates and validates in Core" | not letInstCoreOk]
                ++ ["RightOpsQualifiedUse validates in Core" | not rightOpsQualifiedCoreOk]
                ++ ["two qualified sibling modules with the same name conflict" | not (case conflictRes of Left (Module.ModuleNameConflict _ _) -> True; _ -> False)]
                ++ ["qualified bindings keep their origin-specific values" | not qualifiedValuesKeepOrigins]
                ++ ["equal same-name declarations from sibling modules conflict" | not (case twinRes of Left (Module.ModuleNameConflict _ _) -> True; _ -> False)]
                ++ [ "two-module hiding conflict on flag is rejected with ModuleNameConflict"
                   | not (case hidingConflictRes of Left (Module.ModuleNameConflict _ _) -> True; _ -> False)
                   ]
                ++ [ "diamond import of prelude across two modules succeeds: " ++ show diamondRes
                   | isLeft diamondRes
                   ]
                ++ ["canonical path aliases of one module retain the same identity" | isLeft canonicalRes]
                ++ ["qualified and hidden imports of one origin merge" | isLeft hiddenQualifiedRes]
                ++ [ "overlapping instances across two modules are rejected with ModuleNameConflict"
                   | not (case overlapInstRes of Left (Module.ModuleNameConflict _ _) -> True; _ -> False)
                   ]
        failures = concat groups ++ filterFailures ++ fixityFailures ++ direct
    mapM_ (putStrLn . ("FAIL: " ++)) failures
    unless (null failures) $ putStrLn (show (length failures) ++ " regression failures") >> exitFailure
  where
    -- \| runs probes against one fixture, reporting load errors directly.
    fixtureGroup label loaded probes = case loaded of
        Left err -> pure [label ++ ": fixture load failed: " ++ show err]
        Right ctx -> runGroup ctx label "" probes
    -- \| identifies module type errors in a load result.
    isModuleTypeError (Left (Module.ModuleTypeError _ _)) = True
    isModuleTypeError _ = False
    -- \| identifies module parse errors in a load result.
    isModuleParseError (Left (Module.ModuleParseError _ _)) = True
    isModuleParseError _ = False

patternSetup :: Text
patternSetup =
    Text.unlines
        [ "isOne :: Nat -> Bool"
        , "isOne (Succ Zero) = True"
        , "isOne _ = False"
        , "pick :: Bool -> List Int -> Int -> Int"
        , "pick _ (x : _) _ = x"
        , "pick True _ z = z"
        , "pick _ _ _ = 0"
        , "positive :: Maybe Int -> Int"
        , "positive (Just x) | x > 0 = x"
        , "positive _ = 0"
        , "nestedJust :: Maybe (Maybe Nat) -> Nat"
        , "nestedJust (Just (Just n)) = n"
        , "nestedJust _ = Zero"
        , "whole :: Maybe Int -> Maybe Int"
        , "whole m@(Just x) = if x > 0 then m else Nothing"
        , "whole Nothing = Nothing"
        , "isMinusOne :: Int -> Bool"
        , "isMinusOne -1 = True"
        , "isMinusOne _ = False"
        , "unitFn :: Unit -> Int"
        , "unitFn () = 1"
        , "firstTwo :: List Int -> Int"
        , "firstTwo [a, b] = a + b"
        , "firstTwo _ = 0"
        , "greet :: List Char -> Int"
        , "greet \"hi\" = 1"
        , "greet _ = 0"
        , "whereFn :: Int -> Int"
        , "whereFn x = y + 1 where"
        , "  y = x * 2"
        , "multi :: Int -> Int"
        , "multi x ="
        , "  let y = x + 1"
        , "  in y * 2"
        , "describe :: Bool -> Int"
        , "describe b = case b of"
        , "  True -> 1"
        , "  False -> 0"
        , "double Zero = Zero"
        , "double (Succ n) = Succ (Succ (double n))"
        ]

recordSetup :: Text
recordSetup =
    Text.unlines
        [ "type PairSame a = Pair a a"
        , "same :: PairSame Int"
        , "same = Pair 1 2"
        , "record Point :: Type where { constructor MkPoint; px :: Int; py :: Int }"
        , "origin :: Point"
        , "origin = Point { px = 1, py = 2 }"
        , "getX :: Point -> Int"
        , "getX (MkPoint a _) = a"
        ]

recordUpdateSetup :: Text
recordUpdateSetup =
    Text.unlines
        [ "record Point :: Type where { constructor MkPoint; px :: Int; py :: Int }"
        , "origin :: Point"
        , "origin = Point { px = 1, py = 2 }"
        , "record Rect :: Type where { constructor MkRect; corner :: Point; width :: Int }"
        , "box :: Rect"
        , "box = Rect { corner = origin, width = 5 }"
        , "record Witness :: Type where { constructor MkWitness; val :: Nat; same :: Id Nat val val }"
        , "wit :: Witness"
        , "wit = Witness { val = Zero, same = Refl Nat Zero }"
        , "mkAt :: Int -> Int -> Point"
        , "mkAt px py = Point { px, py }"
        , "mixed :: Int -> Point"
        , "mixed py = Point { px = 7, py }"
        , "moveX :: Int -> Point -> Point"
        , "moveX n p = p { px = n }"
        , "grow :: Rect -> Rect"
        , "grow r = r { width = r.width + 1 }"
        , "three :: Nat"
        , "three = Succ (Succ (Succ Zero))"
        , "kImp :: {p :: Type} -> p -> Type"
        , "kImp _ = Nat"
        , "record Box (a :: Type) :: Type where { constructor MkBox; item :: a; count :: Int }"
        , "natBox :: Box Nat"
        , "natBox = Box { item = Zero, count = 1 }"
        , "inc :: Int -> Int"
        , "inc n = n + 1"
        , "addInts :: Int -> Int -> Int"
        , "addInts a b = a + b"
        ]

classSetup :: Text
classSetup =
    Text.unlines
        [ "class Shape a where { area :: a -> Int }"
        , "data Sq = Sq Int"
        , "instance Shape Sq where { area = \\s -> case s of { Sq n -> n * n } }"
        , "data Color = Red | Green"
        , "instance Eq Color where { (==) = \\x y -> case x of { Red -> case y of { Red -> True ; Green -> False } ; Green -> case y of { Red -> False ; Green -> True } }; (/=) = \\x y -> False }"
        , "allEq :: Eq a => a -> a -> Bool"
        , "allEq x y = x == y"
        , "data Box a = Box a"
        , "instance Eq a => Eq (Box a) where { (==) = \\x y -> case x of { Box p -> case y of { Box q -> p == q } }; (/=) = \\x y -> False }"
        , "data V = V Int"
        , "unV :: V -> Int"
        , "unV (V n) = n"
        , "instance Add V where { (+) = \\x y -> V (unV x + unV y) }"
        , "instance Eq V where { (==) = \\x y -> unV x == unV y; (/=) = \\x y -> unV x /= unV y }"
        , "instance Ord V where { compare = \\x y -> compare (unV x) (unV y); (<) = \\x y -> unV x < unV y; (<=) = \\x y -> unV x <= unV y; (>) = \\x y -> unV x > unV y; (>=) = \\x y -> unV x >= unV y }"
        , "eqVal x y = x == y"
        , "sameList x = [x] == [x]"
        , "samePair x = (x, 1) == (x, 2)"
        , "ltOrEq :: Ord a => a -> a -> Bool"
        , "ltOrEq x y = or (x < y) (x == y)"
        , "memptyAndMore :: Monoid a => a -> a"
        , "memptyAndMore x = x <> empty"
        , "listEqViaOrd :: Ord a => List a -> List a -> Bool"
        , "listEqViaOrd xs ys = xs == ys"
        , "class ChainA a where { chainA :: a -> Int }"
        , "class ChainA a => ChainB a where { chainB :: a -> Int }"
        , "class ChainB a => ChainC a where { chainC :: a -> Int }"
        , "useChainA :: ChainC a => a -> Int"
        , "useChainA x = chainA x"
        , "data ChainT = ChainVal"
        , "instance ChainA ChainT where { chainA _ = 42 }"
        , "instance ChainB ChainT where { chainB _ = 43 }"
        , "instance ChainC ChainT where { chainC _ = 44 }"
        , "class FunctorInferred f where { fmapInferred :: (a -> b) -> f a -> f b }"
        , "instance FunctorInferred Maybe where { fmapInferred _ Nothing = Nothing; fmapInferred f (Just x) = Just (f x) }"
        , "instance FunctorInferred List where { fmapInferred = map }"
        , "addOne x = x + 1"
        , "class Measure a where { measure :: a -> Int; twiceMeasure :: a -> Int }"
        , "data Marker = Marker Int"
        , "instance Measure Marker where { measure = \\m -> case m of { Marker n -> n }; twiceMeasure = \\m -> case m of { Marker n -> n + n } }"
        , "both :: Eq a => Ord a => a -> a -> Bool"
        , "both x y = x == y"
        ]

mutualSetup :: Text
mutualSetup =
    Text.unlines
        [ "isEvenNat :: Nat -> Bool"
        , "isEvenNat Zero = True"
        , "isEvenNat (Succ n) = isOddNat n"
        , "isOddNat :: Nat -> Bool"
        , "isOddNat Zero = False"
        , "isOddNat (Succ n) = isEvenNat n"
        , "inferredEven Zero = True"
        , "inferredEven (Succ n) = inferredOdd n"
        , "inferredOdd Zero = False"
        , "inferredOdd (Succ n) = inferredEven n"
        , "fwdEven :: Nat -> Bool"
        , "fwdOdd :: Nat -> Bool"
        , "fwdEven Zero = True"
        , "fwdEven (Succ n) = fwdOdd n"
        , "fwdOdd Zero = False"
        , "fwdOdd (Succ n) = fwdEven n"
        , "whereParity :: Nat -> Bool"
        , "whereParity n = ev n where"
        , "  ev Zero = True"
        , "  ev (Succ k) = od k"
        , "  od Zero = False"
        , "  od (Succ k) = ev k"
        , "data Tree a = Leaf a | Node (Forest a)"
        , "data Forest a = FNil | FCons (Tree a) (Forest a)"
        , "treeSize :: Tree a -> Int"
        , "treeSize (Leaf _) = 1"
        , "treeSize (Node f) = forestSize f"
        , "forestSize :: Forest a -> Int"
        , "forestSize FNil = 0"
        , "forestSize (FCons t f) = treeSize t + forestSize f"
        ]

operatorSetup :: Text
operatorSetup =
    Text.unlines
        [ "infixr 5 :>"
        , "data Stream a = Done | a :> Stream a"
        , "data Pairing = Int :* Int"
        , "data Tree = Leaf | (:^:) Tree Tree"
        , "streamSum :: Stream Int -> Int"
        , "streamSum Done = 0"
        , "streamSum (x :> rest) = x + streamSum rest"
        , "firstOf :: Stream a -> Maybe a"
        , "firstOf ((:>) x _) = Just x"
        , "firstOf Done = Nothing"
        , "productOf :: Pairing -> Int"
        , "productOf (a :* b) = a * b"
        , "treeSize :: Tree -> Int"
        , "treeSize Leaf = 0"
        , "treeSize (l :^: r) = 1 + treeSize l + treeSize r"
        ]

-- | defines records that share a field name for projection checks.
sharedFieldSetup :: Text
sharedFieldSetup =
    Text.unlines
        [ "record First :: Type where { constructor MkFirst; val :: Int }"
        , "record Second :: Type where { constructor MkSecond; val :: Bool }"
        , "first :: First"
        , "first = MkFirst 3"
        , "second :: Second"
        , "second = MkSecond True"
        ]

-- | defines operators whose symbols begin with syntax punctuation.
maximalMunchSetup :: Text
maximalMunchSetup =
    Text.unlines
        [ "infixl 6 <->"
        , "infixr 6 ->>"
        , "infixl 5 ::>"
        , "infixl 6 -->"
        , "(<->) :: Int -> Int -> Int"
        , "(<->) a b = a - b"
        , "(->>) :: Int -> Int -> Int"
        , "(->>) a b = a - b"
        , "(-->) :: Int -> Int -> Int"
        , "(-->) a b = a + b"
        , "data Snoc a = Empty | Snoc a ::> a"
        , "snocSum :: Snoc Int -> Int"
        , "snocSum Empty = 0"
        , "snocSum (rest ::> x) = snocSum rest + x"
        , "snocLast :: Snoc Int -> Int"
        , "snocLast Empty = 0"
        , "snocLast (_ ::> x) = x"
        ]

-- | defines operators using one shared fixity declaration.
fixityListSetup :: Text
fixityListSetup =
    Text.unlines
        [ "infixr 6 +++, ***"
        , "(+++) :: Int -> Int -> Int"
        , "(+++) a b = a - b"
        , "(***) :: Int -> Int -> Int"
        , "(***) a b = a * b"
        ]

-- | defines infix functions and instance methods.
infixDefinitionSetup :: Text
infixDefinitionSetup =
    Text.unlines
        [ "infixl 6 <->"
        , "(<->) :: Int -> Int -> Int"
        , "a <-> b = a - b"
        , "infixr 5 +++"
        , "(+++) :: List a -> List a -> List a"
        , "[] +++ ys = ys"
        , "(x : xs) +++ ys = x : (xs +++ ys)"
        , "(|>) :: Maybe Int -> Int -> Int"
        , "Just x |> _ = x"
        , "Nothing |> d = d"
        , "(<**>) :: Int -> Int -> Int -> Int"
        , "(a <**> b) c = a + b * c"
        , "(<=>) :: Int -> Int -> Int"
        , "x <=> y"
        , "  | x > y = 1"
        , "  | x < y = 0 - 1"
        , "  | otherwise = 0"
        , "data Color = Red | Green"
        , "instance Eq Color where"
        , "    Red == Red = True"
        , "    Green == Green = True"
        , "    _ == _ = False"
        , "    Red /= Red = False"
        , "    Green /= Green = False"
        , "    _ /= _ = True"
        , "localInfix :: Int -> Int"
        , "localInfix n = n <+> 1"
        , "  where"
        , "    a <+> b = a - b"
        ]

-- | defines function clauses with guarded patterns.
clauseGuardSetup :: Text
clauseGuardSetup =
    Text.unlines
        [ "lookupDefault :: Int -> Maybe Int -> Int"
        , "lookupDefault _ m | Just v <- m = v"
        , "lookupDefault d _ = d"
        , "positiveJust :: Maybe Int -> Int"
        , "positiveJust m"
        , "  | Just v <- m, v > 0 = v"
        , "  | otherwise = 0"
        , "headOr :: Int -> List Int -> Int"
        , "headOr d xs"
        , "  | y : _ <- xs = y"
        , "  | otherwise = d"
        ]

-- | defines case branches with local bindings.
caseWhereSetup :: Text
caseWhereSetup =
    Text.unlines
        [ "classify :: Maybe Int -> Int"
        , "classify m = case m of"
        , "    Just v"
        , "        | big -> 2"
        , "        | otherwise -> 1"
        , "      where"
        , "        big = v > 10"
        , "    Nothing -> 0"
        , "doubled :: Maybe Int -> Int"
        , "doubled m = case m of"
        , "    Just v -> double v"
        , "      where"
        , "        double :: Int -> Int"
        , "        double n = n * 2"
        , "    Nothing -> 0"
        , "equationWhere :: Maybe Int -> Int"
        , "equationWhere m = case m of"
        , "    Just v -> v + k"
        , "    Nothing -> k"
        , "    where k = 1"
        , "nestedEquationWhere :: Maybe (Maybe Int) -> Int"
        , "nestedEquationWhere m = case m of"
        , "    Just inner -> case inner of"
        , "        Just v -> v + base"
        , "        Nothing -> base"
        , "    Nothing -> 0"
        , "  where"
        , "    base = 10"
        ]

-- | defines higher-rank function types checked against lambda expressions.
implicitLambdaSetup :: Text
implicitLambdaSetup =
    Text.unlines
        [ "applyImplicit :: ({a :: Type} -> a -> a) -> Int"
        , "applyImplicit f = f {Int} 3"
        , "applyExplicit :: ((a :: Type) -> a -> a) -> Int"
        , "applyExplicit f = f Int 3"
        , "useEq :: ({{d :: Eq Int}} -> Int -> Bool) -> Bool"
        , "useEq f = f 3"
        ]

implicitSetup :: Text
implicitSetup =
    Text.unlines
        [ "kImp :: {p :: Type} -> p -> Type"
        , "kImp _ = Nat"
        , "twoImp :: {a b :: Type} -> a -> b -> a"
        , "twoImp x _ = x"
        , "explicitOnly :: Type -> Type"
        , "explicitOnly t = t"
        ]

derivingSetup :: Text
derivingSetup =
    Text.unlines
        [ "data Color = Red | Green | Blue deriving (Eq, Ord, Show, DecEq)"
        , "data Shape = Circle Int | Rect Int Int deriving (Eq, Ord, Show)"
        , "data Tree a = Leaf | Node (Tree a) a (Tree a)"
        , "  deriving (Eq, Ord, Show, DecEq)"
        , "data Wrap a = Wrap (Maybe a) deriving (Eq, Show)"
        , "data Tagged = Tag Color Nat deriving (Eq, Ord, Show, DecEq)"
        , "data Sum = Int :+ Int deriving (Show)"
        , "data Rose a = Rose a (Forest a) deriving (Eq, Show, DecEq)"
        , "data Forest a = FNil | FCons (Rose a) (Forest a) deriving (Eq, Show, DecEq)"
        , "sampleRose :: Rose Nat"
        , "sampleRose = Rose Zero (FCons (Rose (Succ Zero) FNil) FNil)"
        , "record Point :: Type where"
        , "    constructor MkPoint"
        , "    px :: Int"
        , "    py :: Int"
        , "  deriving (Eq, Show)"
        , "record NatPoint :: Type where"
        , "    constructor MkNatPoint"
        , "    nx :: Nat"
        , "    ny :: Nat"
        , "  deriving (DecEq)"
        , "someNats :: List (Maybe Nat)"
        , "someNats = [Just Zero, Nothing]"
        , "IsNo :: {p :: Prop} -> Dec p -> Type"
        , "IsNo (Yes _) = Void"
        , "IsNo (No _) = Top"
        , "refutation :: {p :: Prop} -> (d :: Dec p) -> IsNo d -> p -> Void"
        , "refutation (No contra) _ = contra"
        , "refutation (Yes _) absurd = abort (p -> Void) absurd"
        ]

proofSetup :: Text
proofSetup =
    Text.unlines
        [ "three :: Nat"
        , "three = Succ (Succ (Succ Zero))"
        , "four :: Nat"
        , "four = Succ three"
        , "seven :: Nat"
        , "seven = Succ (Succ (Succ four))"
        , "plusZero :: (n :: Nat) -> Id Nat (addition n Zero) n"
        , "plusZero Zero = Refl Nat Zero"
        , "plusZero (Succ k) = cong Succ (plusZero k)"
        , "decided :: {p :: Prop} -> Dec p -> Bool"
        , "decided (Yes _) = True"
        , "decided (No _) = False"
        ]

indexedSetup :: Text
indexedSetup =
    Text.unlines
        [ "data Vec (a :: Type) :: Nat -> Type where"
        , "  VNil :: Vec a Zero"
        , "  VCons :: {k :: Nat} -> a -> Vec a k -> Vec a (Succ k)"
        , "vhead :: Vec a (Succ n) -> a"
        , "vhead (VCons x _) = x"
        , "vtail :: Vec a (Succ n) -> Vec a n"
        , "vtail (VCons _ xs) = xs"
        , "vappend :: Vec a n -> Vec a m -> Vec a (addition n m)"
        , "vappend VNil ys = ys"
        , "vappend (VCons x xs) ys = VCons x (vappend xs ys)"
        , "vmap :: (a -> b) -> Vec a n -> Vec b n"
        , "vmap _ VNil = VNil"
        , "vmap f (VCons x xs) = VCons (f x) (vmap f xs)"
        , "data Vec2 a :: Nat -> Type where"
        , "  VNil2 :: Vec2 a Zero"
        , "  VCons2 :: {n :: Nat} -> a -> Vec2 a n -> Vec2 a (Succ n)"
        , "vhead2 :: Vec2 a (Succ n) -> a"
        , "vhead2 (VCons2 x _) = x"
        , "data Vec3 a :: Nat -> Type where"
        , "  VNil3 :: Vec3 a Zero"
        , "  VCons3 :: a -> Vec3 a k -> Vec3 a (Succ k)"
        , "vhead3 :: Vec3 a (Succ n) -> a"
        , "vhead3 (VCons3 x _) = x"
        , "data Fin :: Nat -> Type where"
        , "  FZ :: {n :: Nat} -> Fin (Succ n)"
        , "  FS :: {n :: Nat} -> Fin n -> Fin (Succ n)"
        , "absurdFin :: Fin Zero -> a"
        , "absurdFin x = case x of {}"
        , "finToNat :: Fin n -> Nat"
        , "finToNat FZ = Zero"
        , "finToNat (FS k) = Succ (finToNat k)"
        , "sym :: Id a x y -> Id a y x"
        , "sym Refl = Refl"
        , "trans :: Id a x y -> Id a y z -> Id a x z"
        , "trans Refl Refl = Refl"
        , "congIdx :: (f :: a -> b) -> Id a x y -> Id b (f x) (f y)"
        , "congIdx f Refl = Refl"
        , "subst :: (p :: a -> Type) -> Id a x y -> p x -> p y"
        , "subst _ Refl px = px"
        , "absurdZeroEqSucc :: Id Nat Zero (Succ Zero) -> a"
        , "absurdZeroEqSucc prf = case prf of {}"
        , "symExplicit :: Id a x y -> Id a y x"
        , "symExplicit (Refl _ _) = Refl"
        , "reflVal :: Id Int x y -> Int"
        , "reflVal prf = case prf of { Refl _ v -> v }"
        ]

negationSetup :: Text
negationSetup =
    Text.unlines
        [ "data Vec = Vec Int Int"
        , "vecX :: Vec -> Int"
        , "vecX (Vec x _) = x"
        , "vecY :: Vec -> Int"
        , "vecY (Vec _ y) = y"
        , "instance Neg Vec where"
        , "    negate (Vec x y) = Vec (-x) (-y)"
        ]

stringAliasSetup :: Text
stringAliasSetup =
    Text.unlines
        [ "suffixed :: String -> String"
        , "suffixed s = s ++ \"x\""
        , "prefixed :: String -> String"
        , "prefixed s = \"x\" ++ s"
        , "joined :: String -> String -> String"
        , "joined a b = a ++ b"
        , "sameString :: String -> String -> Bool"
        , "sameString a b = a == b"
        , "type Real = Float"
        , "scaled :: Real -> Real"
        , "scaled x = x * 1.5"
        ]

selfInstanceSetup :: Text
selfInstanceSetup =
    Text.unlines
        [ "data Color = Red | Green"
        , "instance Eq Color where"
        , "    Red == Red = True"
        , "    Green == Green = True"
        , "    _ == _ = False"
        , "    a /= b = not (a == b)"
        , "data Lst a = LNil | LCons a (Lst a)"
        , "instance Eq a => Eq (Lst a) where"
        , "    LNil == LNil = True"
        , "    LCons x xs == LCons y ys = x == y && xs == ys"
        , "    _ == _ = False"
        , "    a /= b = not (a == b)"
        ]

modSetup :: Text
modSetup =
    Text.unlines
        [ "data Wrap = Wrap Int"
        , "unWrap :: Wrap -> Int"
        , "unWrap (Wrap n) = n"
        , "instance Mod Wrap where"
        , "    (%) = \\x y -> Wrap (unWrap x % unWrap y)"
        , "polyMod :: Mod a => a -> a -> a"
        , "polyMod x y = x % y"
        ]

lazyNatSetup :: Text
lazyNatSetup =
    Text.unlines
        [ "data LazyNat = LZ | LS (Unit -> LazyNat)"
        , "instance Inhabited LazyNat where"
        , "    default = LZ"
        , "partial nonstandard :: Unit -> LazyNat"
        , "nonstandard u = LS nonstandard"
        , "hasAtLeast :: Nat -> LazyNat -> Bool"
        , "hasAtLeast Zero _ = True"
        , "hasAtLeast (Succ _) LZ = False"
        , "hasAtLeast (Succ n) (LS f) = hasAtLeast n (f unit)"
        ]

byRunSetup :: Text
byRunSetup =
    Text.unlines
        [ lazyNatSetup
        , "partial loopBool :: Unit -> Bool"
        , "loopBool u = loopBool u"
        , "ioHelper :: Unit -> Bool"
        , "ioHelper _ = let act = primIOPutStrLn \"impure\" in True"
        ]

batch3Setup :: Text
batch3Setup =
    Text.unlines
        [ "T :: Type"
        , "T = Nat"
        , "fn :: Nat -> Nat -> Type"
        , "fn _ _ = T"
        , "f :: Nat -> Nat"
        , "f _ = Zero"
        , "data Big :: Type 1 where"
        , "    Big :: Type -> Big"
        , "poly :: {A :: Type} -> (A -> A) -> A -> A"
        , "poly fnArg x = fnArg x"
        , "fnBig :: Big -> Big"
        , "fnBig x = x"
        , "shadowOtherwiseFallback :: Bool -> Nat"
        , "shadowOtherwiseFallback b = case b of"
        , "    True | otherwise -> Zero where { otherwise = False }"
        , "    _ -> Succ Zero"
        , "shadowClauseOtherwise :: Bool -> Nat"
        , "shadowClauseOtherwise True | otherwise = Zero"
        , "  where"
        , "    otherwise = False"
        , "shadowClauseOtherwise _ = Succ Zero"
        , "data Dep :: Type where"
        , "    MkDep :: {n :: Nat} -> Dep"
        ]
