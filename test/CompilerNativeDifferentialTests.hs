{-# LANGUAGE OverloadedStrings #-}

module CompilerNativeDifferentialTests (testCompilerNativeDifferential) where

import AST (Expression (..), Identifier (..), Literal (..))
import Compiler.Codegen.LLVM (renderLLVM)
import Compiler.LCNF (CModule (..), FunDecl (..))
import Compiler.LCNF.CaseOfCase (caseOfCaseLCNF)
import Compiler.LCNF.Calls (prepareCalls)
import Compiler.LCNF.ClosureConvert (closureConvert)
import Compiler.LCNF.DeadArgs (eliminateDeadArguments)
import Compiler.LCNF.Eval (CValue (..), evalLCNF)
import Compiler.LCNF.Heap (HeapOptions (..), HeapResult (..), HeapStats (..), defaultHeapOptions, simulateHeap)
import Compiler.LCNF.Inline (inlineLCNF)
import Compiler.LCNF.Lower (lowerLIR)
import Compiler.LCNF.Ownership (insertReferenceCounts)
import Compiler.LCNF.RC (lintRC)
import Compiler.LCNF.Reachable (retainReachable)
import Compiler.LCNF.Simplify (simplifyLCNF)
import Compiler.LCNF.Specialize (specializeDictionaries)
import Compiler.LCNF.WorkerWrapper (WorkerWrapperStats (..), workerWrapperLCNF)
import Compiler.LIR.Erase (eraseContext)
import Compiler.LIR.Eval (LValue (..), evalModule)
import Control.Exception (finally)
import Control.Monad (foldM, when)
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text
import qualified Data.Text.IO as TextIO
import Evaluation (normalize)
import qualified Module
import Support (assert)
import System.Directory (doesFileExist, findExecutable, removeFile)
import System.Environment (getEnvironment)
import System.Exit (ExitCode (..))
import System.Process (CreateProcess (..), proc, readCreateProcessWithExitCode)
import Text.Read (readMaybe)
import TypeChecker (Context (..), emptyContext)

-- | One heap-heavy program (lists, a tree, a shared array, a closure and boxed
-- strings, integers and floats) must give the same answer at eight stages: NbE,
-- LIR, optimized LCNF, counted LCNF, the heap simulator with and without forced
-- sharing, and the native executable with and without forced sharing.
testCompilerNativeDifferential :: IO ()
testCompilerNativeDifferential =
    (do
        TextIO.writeFile sourcePath source
        loaded <- Module.loadModuleWithGoals emptyContext sourcePath
        context <- case loaded of
            Right (result, []) -> pure result
            other -> fail ("native differential frontend failed: " ++ show other)

        let mainName = Identifier "main"
            surface = do
                expression <- maybe (Left "main is absent") Right (Map.lookup mainName (contextValues context))
                case normalize (contextEnv context) expression of
                    Literal (LitInt value) -> Right value
                    value -> Left ("NbE returned " ++ show value)

        lir <- either (fail . ("native differential erasure failed: " ++) . show) pure (eraseContext context)
        let lirValue = case evalModule lir mainName of
                Right (LValLit (LitInt value)) -> Right value
                other -> Left ("LIR returned " ++ show other)
        lowered <- stage "lowering" (lowerLIR lir)
        let run = foldM (\cmodule (name, step) -> step name cmodule)
        specialized <-
            run
                lowered
                [ ("closure conversion", \name -> stage name . closureConvert)
                , ("simplification", pass' simplifyLCNF)
                , ("call preparation", \name -> stage name . prepareCalls)
                , ("dictionary specialization", pass' specializeDictionaries)
                ]
        (workers, workerStats) <- stage "worker specialization" (workerWrapperLCNF specialized)
        assert (workerClones workerStats >= 1 && workerRewrittenSites workerStats >= 1) ("the corpus has a specialized scalar call: " ++ show workerStats)
        assert (any (\declaration -> "affine$ww" `Text.isPrefixOf` unIdentifier (funName declaration) && null (funParams declaration)) (Map.elems (cmoduleDeclarations workers))) "an affine worker without parameters exists right after specialization"
        optimized <-
            run
                workers
                [ ("inlining", pass' inlineLCNF)
                , ("simplification", pass' simplifyLCNF)
                , ("call preparation", \name -> stage name . prepareCalls)
                , ("simplification", pass' simplifyLCNF)
                , ("case-of-case", pass' caseOfCaseLCNF)
                , ("simplification", pass' simplifyLCNF)
                , ("dead arguments", pass' eliminateDeadArguments)
                , ("simplification", pass' simplifyLCNF)
                ]
        reachable <- stage "reachability" (retainReachable [mainName] optimized)
        counted <- stage "reference counting" (insertReferenceCounts reachable)
        assert (lintRC counted == Right ()) "the counted corpus passes the RC lint"
        let evaluated cmodule = case evalLCNF cmodule mainName [] of
                Right (CValLit (LitInt value)) -> Right value
                other -> Left ("LCNF returned " ++ show other)
            simulated options = case simulateHeap options counted mainName [] of
                Right result -> case heapValue result of
                    CValLit (LitInt value) -> Right (value, heapStats result)
                    other -> Left ("the heap simulator returned " ++ show other)
                Left failure -> Left ("the heap simulator failed: " ++ show failure)
            normalHeap = simulated defaultHeapOptions
            forcedHeap = simulated defaultHeapOptions{heapForceShared = True}
        assert (normalHeap == simulated defaultHeapOptions && forcedHeap == simulated defaultHeapOptions{heapForceShared = True}) "heap simulation is deterministic"
        case (normalHeap, forcedHeap) of
            (Right (_, normal), Right (_, forced)) -> do
                assert (heapAllocations normal == heapFrees normal && heapAllocations forced == heapFrees forced) "both heap runs drain every object"
                assert (heapReuseHits normal > 0) "normal execution reuses constructor blocks"
                assert (heapReuseHits forced == 0 && heapReuseMisses forced > 0) "forced sharing never reuses a block"
                assert (heapAllocations forced > heapAllocations normal) "forced sharing allocates more"
                assert (all (\stats -> heapPeakLiveObjects stats > 0 && heapPeakLiveObjects stats <= 128) [normal, forced]) ("peak live objects stay small: " ++ show (heapPeakLiveObjects normal, heapPeakLiveObjects forced))
            other -> assert False ("both heap runs succeed: " ++ show other)

        llvm <- either (fail . ("native differential LLVM failed: " ++) . show) pure (renderLLVM counted)
        TextIO.writeFile llvmPath llvm
        opt <- requireTool "opt"
        clang <- requireTool "clang"
        (verifyCode, verifyOut, verifyErr) <-
            readCreateProcessWithExitCode (proc opt ["-passes=verify", "-disable-output", llvmPath]) ""
        assert (verifyCode == ExitSuccess) ("native differential LLVM verifies: " ++ verifyOut ++ verifyErr)
        (buildCode, buildOut, buildErr) <-
            readCreateProcessWithExitCode
                (proc clang ["-DAMB_DEBUG", "-Irts", "test/native_differential_harness.c", "rts/amb_rts.c", llvmPath, "-lm", "-o", binaryPath])
                ""
        assert (buildCode == ExitSuccess) ("native differential executable links: " ++ buildOut ++ buildErr)
        environment <- getEnvironment
        let without = [(key, value) | (key, value) <- environment, key /= "AMB_RTS_FORCE_SHARE"]
            nativeRun extra = do
                (code, out, err) <- readCreateProcessWithExitCode ((proc binaryPath []){env = Just (extra ++ without)}) ""
                pure (code, maybe (Left ("native returned " ++ show out)) Right (readMaybe (Text.unpack (Text.strip (Text.pack out)))) :: Either String Integer, err)
        (normalCode, nativeNormal, normalErr) <- nativeRun []
        (forcedCode, nativeForced, forcedErr) <- nativeRun [("AMB_RTS_FORCE_SHARE", "1")]
        assert (normalCode == ExitSuccess) ("the native executable exits cleanly with no live objects: " ++ normalErr)
        assert (forcedCode == ExitSuccess) ("the native executable exits cleanly under forced sharing: " ++ forcedErr)
        let observations =
                [ surface
                , lirValue
                , evaluated reachable
                , evaluated counted
                , fst <$> normalHeap
                , fst <$> forcedHeap
                , nativeNormal
                , nativeForced
                ]
        assert (observations == replicate 8 (Right 155)) ("all eight stages agree on 155: " ++ show observations)
    )
        `finally` mapM_ removeIfPresent [sourcePath, llvmPath, binaryPath]
  where
    stage :: Show e => String -> Either e a -> IO a
    stage name = either (\failure -> fail ("native differential " ++ name ++ " failed: " ++ show failure)) pure
    pass' :: Show e => (CModule -> Either e (CModule, stats)) -> String -> CModule -> IO CModule
    pass' run name cmodule = stage name (fmap fst (run cmodule))
    sourcePath = "/tmp/ambiguos-native-differential.amb"
    llvmPath = "/tmp/ambiguos-native-differential.ll"
    binaryPath = "/tmp/ambiguos-native-differential"
    source =
        Text.unlines
            [ "data Bool :: Type where"
            , "    False :: Bool"
            , "    True :: Bool"
            , ""
            , "data List a = [] | (:) a (List a)"
            , ""
            , "data Tree = Leaf | Node Int Tree Tree"
            , ""
            , "mapInc :: List Int -> List Int"
            , "mapInc [] = []"
            , "mapInc (x : xs) = primIntAdd x 1 : mapInc xs"
            , ""
            , "filterNonZero :: List Int -> List Int"
            , "filterNonZero [] = []"
            , "filterNonZero (x : xs) = case primIntEq x 0 of"
            , "    True -> filterNonZero xs"
            , "    False -> x : filterNonZero xs"
            , ""
            , "sumList :: List Int -> Int"
            , "sumList [] = 0"
            , "sumList (x : xs) = primIntAdd x (sumList xs)"
            , ""
            , "updateTree :: Int -> Int -> Tree -> Tree"
            , "updateTree target replacement Leaf = Leaf"
            , "updateTree target replacement (Node key left right) = case primIntEq target key of"
            , "    True -> Node replacement left right"
            , "    False -> Node key (updateTree target replacement left) right"
            , ""
            , "sumTree :: Tree -> Int"
            , "sumTree Leaf = 0"
            , "sumTree (Node key left right) = primIntAdd key (primIntAdd (sumTree left) (sumTree right))"
            , ""
            , "twice :: (Int -> Int) -> Int -> Int"
            , "twice f x = f (f x)"
            , ""
            , "listPart :: Int"
            , "listPart = sumList (mapInc (1 : 2 : 3 : 4 : []))"
            , ""
            , "filterPart :: Int"
            , "filterPart = sumList (filterNonZero (0 : 1 : 0 : 2 : []))"
            , ""
            , "treePart :: Int"
            , "treePart = sumTree (updateTree 2 9 (Node 0 (Node 2 Leaf Leaf) Leaf))"
            , ""
            , "arrayPart :: Int"
            , "arrayPart = let base = primArrayNew 3 1 in let changed = primArraySet base 1 9 in primIntAdd (primArrayGet base 1) (primIntAdd (primArrayGet changed 1) (primArrayLength changed))"
            , ""
            , "closurePart :: Int"
            , "closurePart = twice (\\x -> primIntAdd x 2) 1"
            , ""
            , "stringPart :: Int"
            , "stringPart = primStringLength (primStringAppend \"ab\" \"cd\")"
            , ""
            , "bigPart :: Int"
            , "bigPart = primIntMod (primIntAdd 4611686018427387903 1) 97"
            , ""
            , "floatPart :: Int"
            , "floatPart = primFloatToInt (primFloatAdd 1.5 2.5)"
            , ""
            , "affine :: Int -> Int -> Int"
            , "affine factor x = primIntAdd (primIntMul factor x) factor"
            , ""
            , "scalarPart :: Int"
            , "scalarPart = affine 3 4"
            , ""
            , "main :: Int"
            , "main = primIntAdd scalarPart (primIntAdd listPart (primIntAdd filterPart (primIntAdd treePart (primIntAdd arrayPart (primIntAdd closurePart (primIntAdd stringPart (primIntAdd bigPart floatPart)))))))"
            ]
    removeIfPresent path = doesFileExist path >>= \exists -> when exists (removeFile path)
    requireTool name = do
        found <- findExecutable name
        maybe (fail (name ++ " is required for native differential tests")) pure found
