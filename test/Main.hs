module Main (main) where

import CompilerTests (testCompiler)
import EvaluationTests (testEvaluation)
import InferenceTests (testInference)
import PropertyTests (testProperties)
import Regressions (testRegressions)
import SyntaxTests (testParser, testSyntax)

main :: IO ()
main = do
    testCompiler
    testSyntax
    preludeContext <- testInference
    testEvaluation
    testParser
    testRegressions preludeContext
    testProperties preludeContext
    putStrLn "ok"
