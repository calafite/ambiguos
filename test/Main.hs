-- author: Walter Linhares
-- created: 2026-11-13
-- modified: 2026-12-26
module Main (main) where

import CompilerCallTests (testCompilerCalls)
import CompilerCaseOfCaseTests (testCompilerCaseOfCase)
import CompilerWorkerWrapperTests (testCompilerWorkerWrapper)
import CompilerClosureTests (testCompilerClosures)
import CompilerDifferentialTests (testCompilerDifferential)
import CompilerErasureTests (testCompilerErasure)
import CompilerHeapTests (testCompilerHeap)
import CompilerIndexTests (testCompilerIndex)
import CompilerMotiveTests (testCompilerMotives)
import CompilerNativeDifferentialTests (testCompilerNativeDifferential)
import CompilerLCNFLowerTests (testCompilerLCNFLower)
import CompilerOwnershipTests (testCompilerOwnership)
import CompilerRCTests (testCompilerRC)
import CompilerReuseTests (testCompilerReuse)
import CompilerReachableTests (testCompilerReachable)
import CompilerSimplifyTests (testCompilerSimplify)
import CompilerSpecializeTests (testCompilerSpecialize)
import CompilerLLVMTests (testCompilerLLVM, testLLVMDriver, testLLVMFloats, testLLVMHigherOrder, testLLVMArrays, testLLVMIO, testLLVMStrings)
import CompilerDeadArgumentTests (testCompilerDeadArguments)
import CompilerInlineTests (testCompilerInline)
import CompilerLCNFTests (testCompilerLCNF)
import CompilerLIRTests (testCompilerLIR)
import CompilerTests (testCompiler)
import CoreCaseTests (testCoreCase)
import CoreConversionOperationTests (testCoreConversionOperations)
import CoreDataTests (testCoreData)
import CoreBudgetTests (testCoreBudget)
import CoreExplainTests (testCoreExplain)
import CoreTermTests (testCoreTerms)
import CoreDictionaryTests (testCoreDictionaries)
import CoreFunctionFieldTests (testCoreFunctionFields)
import CoreIdentityTests (testCoreIdentity)
import CoreQuotientTests (testCoreQuotients)
import CorePropextTests (testCorePropext)
import CoreAccessFixTests (testCoreAccessFix)
import AccessFixTests (testAccessFix)
import CorePrimitiveTests (testCorePrimitives)
import CoreLevelTests (testCoreLevels)
import CoreSortLevelTests (testSortLevels)
import CoreProofConversionTests (testCoreProofConversion)
import CoreReadingTests (testCoreReading)
import BinderRenamingTests (testBinderRenaming)
import BinderSeparationTests (testBinderSeparation)
import AlphaEquivalenceTests (testAlphaEquivalence)
import BoundedArithmeticTests (testBoundedArithmetic)
import BranchOrderTests (testBranchOrder)
import BuiltinDataTests (testBuiltinData)
import CharacterTests (testCharacters)
import DatatypeGroupTests (testDatatypeGroups)
import CoreIrrelevanceTests (testCoreIrrelevance)
import CoreIndexEquationTests (testCoreIndexEquations)
import CoreNestedCaseTests (testCoreNestedCase)
import CorePropTests (testCoreProp)
import CoreSpecialCaseTests (testCoreSpecialCase)
import CoreTerminationTests (testCoreTermination)
import CoreLowerTests (testCoreLowering)
import CoreTests (testCore)
import CoreTextTests (testCoreText)
import CoreVoidCaseTests (testCoreVoidCase)
import DeclarationOrderTests (testDeclarationOrder)
import EtaTests (testEta)
import EvaluationTests (testEvaluation)
import FunctionFieldTests (testFunctionFields)
import GuardedUnfoldingTests (testGuardedUnfolding)
import InferenceTests (testInference)
import IdentityTests (testIdentity)
import InjectivityTests (testInjectivity)
import IrrelevanceTests (testIrrelevance)
import ClauseMeaningTests (testClauseMeaning)
import FloatLiteralTests (testFloatLiterals)
import CoreLocalRecursionTests (testCoreLocalRecursion)
import LocalDefinitionTests (testLocalDefinitions)
import MetavariableScopeTests (testMetavariableScope)
import ModuleMergeTests (testModuleMerge)
import PreludeTrustTests (testPreludeTrust)
import UnsolvedImplicitTests (testUnsolvedImplicit)
import CoreGateTests (testCoreGate)
import OperatorMeaningTests (testOperatorMeaning)
import PrimitiveQuoteTests (testPrimitiveQuotes)
import ReaderAgreementTests (testReaderAgreement)
import SharedNameTests (testSharedNames)
import PropGuardTests (testPropGuard)
import PropextTests (testPropext)
import QuotientTests (testQuotients)
import ProofConversionTests (testProofConversion)
import ProofErasureTests (testProofErasure)
import PropertyTests (testProperties)
import Regressions (testRegressions)
import ExploitTests (testExploitProbes)
import RunCastTests (testRunCasts)
import RunFactTests (testRunFacts)
import RunProofTests (testRunProofs)
import RuntimeTests (testRuntimeABI)
import SharedGlobalTests (testSharedGlobals)
import StuckMatchTests (testStuckMatches)
import SyntaxTests (testParser, testSyntax)
import TerminationTests (testTermination)
import TextIndexTests (testTextIndices)
import WellFoundedTests (testWellFounded)
import MeasureFixTests (testMeasureFix)

-- | run the complete unit and regression suite.
main :: IO ()
main = do
    testCompiler
    testRuntimeABI
    testCompilerLLVM
    testCompilerNativeDifferential
    testLLVMDriver
    testLLVMHigherOrder
    testLLVMFloats
    testLLVMStrings
    testLLVMIO
    testLLVMArrays
    testCompilerReachable
    testCompilerSimplify
    testCompilerInline
    testCompilerSpecialize
    testCompilerDeadArguments
    testCompilerCaseOfCase
    testCompilerWorkerWrapper
    testCompilerOwnership
    testCompilerRC
    testCompilerHeap
    testCompilerReuse
    testCompilerLIR
    testCompilerLCNF
    testCore
    testCoreTerms
    testCoreData
    testCoreCase
    testCoreProp
    testCoreIdentity
    testCoreFunctionFields
    testCoreTermination
    testCoreQuotients
    testCorePropext
    testCoreAccessFix
    testCorePrimitives
    testCoreLevels
    testSortLevels
    testCoreProofConversion
    testCoreIrrelevance
    testCoreSpecialCase
    testSyntax
    preludeContext <- testInference
    testRunProofs preludeContext
    testRunFacts preludeContext
    testCoreDictionaries preludeContext
    testExploitProbes
    testGuardedUnfolding preludeContext
    testEta preludeContext
    testCoreLowering preludeContext
    testCompilerErasure preludeContext
    testCompilerIndex preludeContext
    testCompilerMotives preludeContext
    testCompilerDifferential preludeContext
    testCompilerLCNFLower preludeContext
    testCompilerClosures preludeContext
    testCompilerCalls preludeContext
    testEvaluation
    testParser
    testPropGuard preludeContext
    testCoreGate preludeContext
    testCoreReading preludeContext
    testBinderRenaming
    testBinderSeparation preludeContext
    testDatatypeGroups preludeContext
    testBuiltinData
    testBranchOrder preludeContext
    testCharacters preludeContext
    testAlphaEquivalence preludeContext
    testStuckMatches preludeContext
    testTextIndices preludeContext
    testCoreText preludeContext
    testBoundedArithmetic preludeContext
    testPrimitiveQuotes preludeContext
    testCoreNestedCase preludeContext
    testCoreVoidCase preludeContext
    testCoreIndexEquations preludeContext
    testCoreConversionOperations preludeContext
    testOperatorMeaning preludeContext
    testReaderAgreement preludeContext
    testSharedNames preludeContext
    testIrrelevance preludeContext
    testIdentity preludeContext
    testInjectivity preludeContext
    testQuotients preludeContext
    testPropext preludeContext
    testAccessFix preludeContext
    testProofConversion preludeContext
    testDeclarationOrder preludeContext
    testTermination preludeContext
    testRunCasts preludeContext
    testSharedGlobals preludeContext
    testFunctionFields preludeContext
    testWellFounded preludeContext
    testMeasureFix
    testProofErasure preludeContext
    testModuleMerge
    testPreludeTrust preludeContext
    testCoreExplain preludeContext
    testCoreBudget preludeContext
    testUnsolvedImplicit preludeContext
    testMetavariableScope preludeContext
    testLocalDefinitions preludeContext
    testCoreLocalRecursion preludeContext
    testFloatLiterals
    testClauseMeaning preludeContext
    testRegressions preludeContext
    testProperties preludeContext
    putStrLn "ok"
