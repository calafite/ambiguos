module Main (main) where

import CoreTests (testCore)
import EvaluationTests (testEvaluation)
import InferenceTests (testInference)
import PropertyTests (testProperties)
import Regressions (testRegressions)
import SyntaxTests (testParser, testSyntax)

main :: IO ()
main = do
    testCore
    testSyntax
    preludeContext <- testInference
    testEvaluation
    testParser
    testRegressions preludeContext
    testProperties preludeContext
    putStrLn "ok"
