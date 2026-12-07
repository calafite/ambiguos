module Main (main) where

import CompilerLIRTests (testCompilerLIR)
import CompilerTests (testCompiler)
import CoreTests (testCore)
import EvaluationTests (testEvaluation)
import InferenceTests (testInference)
import PropertyTests (testProperties)
import Regressions (testRegressions)
import SyntaxTests (testParser, testSyntax)

main :: IO ()
main = do
    testCompiler
    testCompilerLIR
    testCore
    testSyntax
    preludeContext <- testInference
    testEvaluation
    testParser
    testRegressions preludeContext
    testProperties preludeContext
    putStrLn "ok"
