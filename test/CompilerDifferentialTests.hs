{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-07
-- modified: 2026-12-25
module CompilerDifferentialTests (testCompilerDifferential) where

import AST (Expression (..), Identifier (..), Literal (..), PrimOp (..), Visibility (..))
import Compiler.LIR (LConTag (..), LModule)
import Compiler.LIR.Erase (eraseCheckedExpression, eraseContext, eraseExpression)
import Compiler.LIR.Eval (LValue (..), evalExpression)
import Compiler.LIR.Lint (lintModule)
import Evaluation (normalize)
import Generator (Generator, Seed (..), chooseInt, frequency, resize, runGenerator, sized)
import Parser (parseExpressionWith)
import Support (assert, defineOrDie)
import TypeChecker (Context (..), synthesize)
import qualified Data.Text as Text

testCompilerDifferential :: Context -> IO ()
testCompilerDifferential context = do
    lmodule <- case eraseContext context of
        Left errors -> fail ("differential setup failed to erase: " ++ show errors)
        Right result -> pure result
    assert (lintModule lmodule == Right ()) "differential LIR module lints"

    let integerTerms = samples 240 6 (Seed 0xA11CE) integerTerm
        booleanTerms = samples 160 5 (Seed 0xB001) booleanTerm
        integerFailures = compareTerms context lmodule observeSurfaceInt observeLirInt integerTerms
        booleanFailures = compareTerms context lmodule observeSurfaceBool observeLirBool booleanTerms

    assert
        (null integerFailures)
        ("NbE and LIR agree on generated Int terms" ++ renderFailures integerFailures)
    assert
        (null booleanFailures)
        ("NbE and LIR agree on generated Bool terms" ++ renderFailures booleanFailures)

    regressionContext <-
        defineOrDie context $
            Text.unlines
                [ "diffNested :: Maybe (Maybe Int) -> Int"
                , "diffNested value = case value of"
                , "    Just (Just n) -> n + 1"
                , "    _ -> 0"
                , "diffGuard :: Int -> Int"
                , "diffGuard n = case n of"
                , "    x | x > 10 -> 1"
                , "      | x > 5 -> 2"
                , "    _ -> 3"
                , "diffAlways :: Int -> Int"
                , "diffAlways n = case n of"
                , "    0 -> 5"
                , "    x | _ <- x -> 1"
                , "    3 -> 7"
                , "    _ -> 9"
                , "diffWhere :: Maybe Int -> Int"
                , "diffWhere value = case value of"
                , "    Just n -> result"
                , "      where result = n * 2"
                , "    Nothing -> 0"
                , "diffTwoBlocks :: Int -> List Char -> Int"
                , "diffTwoBlocks (n@_) t | \"cd\" <- t = 100 + v | 1 < n = 110 + v | (u@\"cd\") <- t = 120 + v where { v = 1 + n }"
                , "diffTwoBlocks n (c : ('b' : r)) | \"\" <- r = 300 + w | _ <- n = 310 + w | 2 < n = 320 + w where { w = 1 + n }"
                , "diffTwoBlocks _ _ = 900"
                ]
    regressionModule <- case eraseContext regressionContext of
        Left errors -> fail ("regression differential setup failed to erase: " ++ show errors)
        Right result -> pure result
    let regressionTerms =
            [ "not True"
            , "length [1, 2, 3]"
            , "map (\\x -> x + 1) [1, 2, 3]"
            , "filter even [1, 2, 3, 4]"
            , "show (Just 3)"
            , "addition (Succ (Succ Zero)) (Succ Zero)"
            , "primIntFold 5 0 (\\i acc -> i + acc)"
            , "diffNested (Just (Just 4))"
            , "diffNested (Just Nothing)"
            , "diffTwoBlocks 1 \"ab\""
            , "diffTwoBlocks 1 \"abc\""
            , "diffTwoBlocks 3 \"cd\""
            , "diffTwoBlocks 1 \"a\""
            , "diffGuard 11"
            , "diffGuard 7"
            , "diffGuard 1"
            , "diffAlways 0"
            , "diffAlways 3"
            , "diffWhere (Just 4)"
            , "diffWhere Nothing"
            ]
        regressionFailures =
            [ (source, result)
            | source <- regressionTerms
            , let result = compareWithNormalForm regressionContext regressionModule source
            , result /= Right ()
            ]
    assert
        (null regressionFailures)
        ("NbE normal forms and LIR agree on regression terms: " ++ show regressionFailures)

compareTerms ::
    (Eq observation, Show observation) =>
    Context ->
    LModule ->
    (Context -> Expression -> Either String observation) ->
    (Context -> LModule -> Expression -> Either String observation) ->
    [Expression] ->
    [(Expression, Either String observation, Either String observation)]
compareTerms context lmodule observeSurface observeLir =
    foldr compareOne []
  where
    compareOne term failures =
        let surface = observeSurface context term
            lir = observeLir context lmodule term
         in if surface == lir then failures else (term, surface, lir) : failures

observeSurfaceInt :: Context -> Expression -> Either String Integer
observeSurfaceInt context term = do
    normalized <- normalizeChecked context term
    case normalized of
        Literal (LitInt value) -> Right value
        other -> Left ("NbE returned non-Int normal form: " ++ show other)

observeLirInt :: Context -> LModule -> Expression -> Either String Integer
observeLirInt context lmodule term = do
    expression <- either (Left . show) Right (eraseExpression context term)
    value <- either (Left . show) Right (evalExpression lmodule expression)
    case value of
        LValLit (LitInt result) -> Right result
        other -> Left ("LIR returned non-Int value: " ++ show other)

observeSurfaceBool :: Context -> Expression -> Either String Bool
observeSurfaceBool context term = do
    normalized <- normalizeChecked context term
    case normalized of
        Variable (Identifier "True") -> Right True
        Variable (Identifier "False") -> Right False
        other -> Left ("NbE returned non-Bool normal form: " ++ show other)

observeLirBool :: Context -> LModule -> Expression -> Either String Bool
observeLirBool context lmodule term = do
    expression <- either (Left . show) Right (eraseExpression context term)
    value <- either (Left . show) Right (evalExpression lmodule expression)
    case value of
        LValCon tag [] | conName tag == Identifier "True" -> Right True
        LValCon tag [] | conName tag == Identifier "False" -> Right False
        other -> Left ("LIR returned non-Bool value: " ++ show other)

normalizeChecked :: Context -> Expression -> Either String Expression
normalizeChecked context term =
    case synthesize context term of
        Left diagnostic -> Left ("type checking failed: " ++ show diagnostic)
        Right (elaborated, _, _) -> Right (normalize (contextEnv context) elaborated)

compareWithNormalForm :: Context -> LModule -> Text.Text -> Either String ()
compareWithNormalForm context lmodule source = do
    parsed <- either (Left . show) Right (parseExpressionWith (contextFixities context) source)
    (elaborated, ty, _) <- either (Left . show) Right (synthesize context parsed)
    original <- either (Left . show) Right (eraseCheckedExpression context elaborated ty)
    normalized <-
        either (Left . show) Right
            (eraseCheckedExpression context (normalize (contextEnv context) elaborated) ty)
    originalValue <- either (Left . show) Right (evalExpression lmodule original)
    normalizedValue <- either (Left . show) Right (evalExpression lmodule normalized)
    if originalValue == normalizedValue
        then Right ()
        else Left ("source=" ++ Text.unpack source ++ ", LIR=" ++ show originalValue ++ ", NbE=" ++ show normalizedValue)

integerTerm :: Generator Expression
integerTerm = sized build
  where
    build size
        | size <= 0 = Literal . LitInt . fromIntegral <$> chooseInt (-20) 20
        | otherwise =
            frequency
                [ (4, build 0)
                , (3, binary IntAdd)
                , (3, binary IntSub)
                , (2, binary IntMul)
                , (1, unary IntNeg)
                ]
      where
        smallerTerm = resize (size `div` 2) integerTerm
        unary operation = apply (PrimOp operation) <$> smallerTerm
        binary operation = apply2 (PrimOp operation) <$> smallerTerm <*> smallerTerm

booleanTerm :: Generator Expression
booleanTerm = sized $ \size -> do
    let operand = resize (max 0 (size - 1)) integerTerm
    operation <- frequency [(1, pure IntEq), (1, pure IntLt), (1, pure IntLe), (1, pure IntGt), (1, pure IntGe)]
    apply2 (PrimOp operation) <$> operand <*> operand

samples :: Int -> Int -> Seed -> Generator a -> [a]
samples count size = go count
  where
    go remaining seed generator
        | remaining <= 0 = []
        | otherwise =
            let (value, nextSeed) = runGenerator (resize size generator) size seed
             in value : go (remaining - 1) nextSeed generator

apply :: Expression -> Expression -> Expression
apply = Application Explicit

apply2 :: Expression -> Expression -> Expression -> Expression
apply2 function first second = apply (apply function first) second

renderFailures :: Show observation => [(Expression, Either String observation, Either String observation)] -> String
renderFailures [] = ""
renderFailures failures =
    "\nfirst failures:\n"
        ++ unlines
            [ "  " ++ show term ++ "\n    NbE: " ++ show surface ++ "\n    LIR: " ++ show lir
            | (term, surface, lir) <- take 5 failures
            ]
