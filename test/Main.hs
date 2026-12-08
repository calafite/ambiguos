module Main (main) where

import CompilerDifferentialTests (testCompilerDifferential)
import CompilerErasureTests (testCompilerErasure)
import CompilerIndexTests (testCompilerIndex)
import CompilerMotiveTests (testCompilerMotives)
import CompilerLIRTests (testCompilerLIR)
import CompilerTests (testCompiler)
import CoreLowerTests (testCoreLowering)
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
    testCoreLowering
    testSyntax
    preludeContext <- testInference
    testCompilerErasure preludeContext
    testCompilerIndex preludeContext
    testCompilerMotives preludeContext
    testCompilerDifferential preludeContext
    testEvaluation
    testParser
    testRegressions preludeContext
    testProperties preludeContext
    putStrLn "ok"
