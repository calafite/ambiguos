module Main (main) where

import EvaluationTests (testEvaluation)
import InferenceTests (testInference)
import Regressions (testRegressions)
import SyntaxTests (testParser, testSyntax)

main :: IO ()
main = do
    testSyntax
    preludeContext <- testInference
    testEvaluation
    testParser
    testRegressions preludeContext
    putStrLn "ok"
