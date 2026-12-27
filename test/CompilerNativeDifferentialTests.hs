{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-08
-- modified: 2026-12-27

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
import Compiler.LIR (LModule)
import Compiler.LIR.Erase (eraseContext)
import Compiler.LIR.Eval (LValue (..), evalModule)
import Control.Exception (finally)
import Control.Monad (foldM, when)
import Core.Lower (lowerCheckedContext)
import Core.Validate (validateClosedGlobalEnv)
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

-- | one heap-heavy program (lists, a tree, a shared array, a closure and boxed
-- strings, integers and floats) must give the same answer at eight stages: NbE,
-- LIR, optimized LCNF, counted LCNF, the heap simulator with and without forced
-- sharing, and the native executable with and without forced sharing.
testCompilerNativeDifferential :: IO ()
testCompilerNativeDifferential = do
    runCorpus
    testLazyNatByRun

-- | checks one source corpus at every representation and sharing mode.
runCorpus :: IO ()
runCorpus =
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
        (workers, workerStats) <- optimizeToWorkers lir
        assert (workerClones workerStats >= 1 && workerRewrittenSites workerStats >= 1) ("the corpus has a specialized scalar call: " ++ show workerStats)
        assert (any (\declaration -> "affine$ww" `Text.isPrefixOf` unIdentifier (funName declaration) && null (funParams declaration)) (Map.elems (cmoduleDeclarations workers))) "an affine worker without parameters exists right after specialization"
        (reachable, counted) <- finishCounted mainName workers
        nativeIr <- either (fail . ("native differential LLVM failed: " ++) . show) pure (renderLLVM counted)
        assert
            (all (`Text.isInfixOf` nativeIr) ["@amb_int_div", "@amb_int_mod", "@amb_float_div", "@amb_float_to_int", "@amb_float_truncate", "@amb_int_to_char"])
            "native code calls the runtime integer division, float division, and conversions"
        let (normalHeap, forcedHeap) = simulateBoth counted mainName
        assert (normalHeap == simulateOnce defaultHeapOptions counted mainName && forcedHeap == simulateOnce defaultHeapOptions{heapForceShared = True} counted mainName) "heap simulation is deterministic"
        case (normalHeap, forcedHeap) of
            (Right (_, normal), Right (_, forced)) -> do
                assert (heapAllocations normal == heapFrees normal && heapAllocations forced == heapFrees forced) "both heap runs drain every object"
                assert (heapReuseHits normal > 0) "normal execution reuses constructor blocks"
                assert (heapReuseHits forced == 0 && heapReuseMisses forced > 0) "forced sharing never reuses a block"
                assert (heapAllocations forced > heapAllocations normal) "forced sharing allocates more"
                assert (all (\stats -> heapPeakLiveObjects stats > 0 && heapPeakLiveObjects stats <= 128) [normal, forced]) ("peak live objects stay small: " ++ show (heapPeakLiveObjects normal, heapPeakLiveObjects forced))
            other -> assert False ("both heap runs succeed: " ++ show other)

        (nativeNormal, nativeForced) <- runNative llvmPath binaryPath counted
        let observations =
                [ surface
                , lirValue
                , evaluateLCNF mainName reachable
                , evaluateLCNF mainName counted
                , fst <$> normalHeap
                , fst <$> forcedHeap
                , nativeNormal
                , nativeForced
                ]
        assert (observations == replicate 8 (Right 160)) ("all eight stages agree on 160: " ++ show observations)
    )
        `finally` mapM_ removeIfPresent [sourcePath, llvmPath, binaryPath]
  where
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
            , "bigZeroValue :: Int"
            , "bigZeroValue = 1267650600228229401496703205376"
            , ""
            , "bigZeroDivide :: Int -> Int"
            , "bigZeroDivide value = primIntDiv value 0"
            , ""
            , "bigZeroRemainder :: Int -> Int"
            , "bigZeroRemainder value = primIntMod value 0"
            , ""
            , "bigZeroPart :: Int"
            , "bigZeroPart = primIntAdd (if primIntEq (bigZeroDivide bigZeroValue) 0 then 1 else 0) (if primIntEq (bigZeroRemainder bigZeroValue) bigZeroValue then 1 else 0)"
            , ""
            , "zeroDivisionPart :: Int"
            , "zeroDivisionPart = primIntDiv 7 0"
            , ""
            , "zeroRemainderPart :: Int"
            , "zeroRemainderPart = primIntMod 7 0"
            , ""
            , "floatPart :: Int"
            , "floatPart = primIntAdd (primFloatToInt (primFloatDiv 1.0 0.0)) (primIntAdd (primFloatToInt (primFloatDiv (primFloatNeg 1.0) 0.0)) (primFloatToInt (primFloatDiv 0.0 0.0)))"
            , ""
            , "truncatePart :: Int"
            , "truncatePart = primIntAdd (primFloatTruncate (primFloatDiv 1.0 0.0)) (primIntAdd (primFloatTruncate (primFloatDiv (primFloatNeg 1.0) 0.0)) (primFloatTruncate (primFloatDiv 0.0 0.0)))"
            , ""
            , "characterPart :: Int"
            , "characterPart = primCharToInt (primIntToChar 1114112)"
            , ""
            , "affine :: Int -> Int -> Int"
            , "affine factor x = primIntAdd (primIntMul factor x) factor"
            , ""
            , "scalarPart :: Int"
            , "scalarPart = affine 3 4"
            , ""
            , "main :: Int"
            , "main = primIntAdd scalarPart (primIntAdd listPart (primIntAdd filterPart (primIntAdd treePart (primIntAdd arrayPart (primIntAdd closurePart (primIntAdd stringPart (primIntAdd bigPart (primIntAdd zeroDivisionPart (primIntAdd zeroRemainderPart (primIntAdd bigZeroPart (primIntAdd floatPart (primIntAdd truncatePart characterPart))))))))))))"
            ]

-- | checks lazy natural-number proofs through the native code pipeline.
testLazyNatByRun :: IO ()
testLazyNatByRun =
    (do
        TextIO.writeFile sourcePath lazySource
        loaded <- Module.loadModuleWithGoals emptyContext sourcePath
        context <- case loaded of
            Right (result, []) -> pure result
            other -> fail ("LazyNat byRun frontend failed: " ++ show other)
        coreEnv <- stage "LazyNat byRun core lowering" (lowerCheckedContext context)
        stage "LazyNat byRun core validation" (validateClosedGlobalEnv coreEnv)

        let mainName = Identifier "main"
        lir <- either (fail . ("LazyNat byRun erasure failed: " ++) . show) pure (eraseContext context)
        let lirValue = case evalModule lir mainName of
                Right (LValLit (LitInt value)) -> Right value
                other -> Left ("LIR returned " ++ show other)
        (workers, _) <- optimizeToWorkers lir
        (reachable, counted) <- finishCounted mainName workers
        let (normalHeap, forcedHeap) = simulateBoth counted mainName
        case (normalHeap, forcedHeap) of
            (Right (_, normal), Right (_, forced)) ->
                assert (heapAllocations normal == heapFrees normal && heapAllocations forced == heapFrees forced) "both LazyNat heap runs drain every object"
            other -> assert False ("both LazyNat heap runs succeed: " ++ show other)

        (nativeNormal, nativeForced) <- runNative llvmPath binaryPath counted
        let observations =
                [ lirValue
                , evaluateLCNF mainName reachable
                , evaluateLCNF mainName counted
                , fst <$> normalHeap
                , fst <$> forcedHeap
                , nativeNormal
                , nativeForced
                ]
        assert (observations == replicate 7 (Right 1)) ("all seven LazyNat byRun stages agree on 1: " ++ show observations)
    )
        `finally` mapM_ removeIfPresent [sourcePath, llvmPath, binaryPath]
  where
    sourcePath = "/tmp/ambiguos-lazynat-byrun.amb"
    llvmPath = "/tmp/ambiguos-lazynat-byrun.ll"
    binaryPath = "/tmp/ambiguos-lazynat-byrun"
    lazySource =
        Text.unlines
            [ "data Unit :: Type where"
            , "    Unit :: Unit"
            , ""
            , "data Bool :: Type where"
            , "    False :: Bool"
            , "    True :: Bool"
            , ""
            , "data Nat :: Type where"
            , "    Zero :: Nat"
            , "    Succ :: Nat -> Nat"
            , ""
            , "data LazyNat :: Type where"
            , "    LZ :: LazyNat"
            , "    LS :: (Unit -> LazyNat) -> LazyNat"
            , ""
            , "class Inhabited a where"
            , "    default :: a"
            , ""
            , "instance Inhabited LazyNat where"
            , "    default = LZ"
            , ""
            , "partial nonstandard :: Unit -> LazyNat"
            , "nonstandard u = LS nonstandard"
            , ""
            , "hasAtLeast :: Nat -> LazyNat -> Bool"
            , "hasAtLeast Zero _ = True"
            , "hasAtLeast (Succ _) LZ = False"
            , "hasAtLeast (Succ m) (LS rest) = hasAtLeast m (rest Unit)"
            , ""
            , "has3 :: Id Bool (hasAtLeast (Succ (Succ (Succ Zero))) (nonstandard Unit)) True"
            , "has3 = byRun (hasAtLeast (Succ (Succ (Succ Zero))) (nonstandard Unit))"
            , ""
            , "main :: Int"
            , "main = J Bool (hasAtLeast (Succ (Succ (Succ Zero))) (nonstandard Unit)) (\\_ _ -> Int) (case hasAtLeast (Succ (Succ (Succ Zero))) (nonstandard Unit) of { True -> 1; False -> 0 }) True has3"
            ]

-- | turns one pipeline failure into a named test failure.
stage :: Show e => String -> Either e a -> IO a
stage name = either (\failure -> fail ("native differential " ++ name ++ " failed: " ++ show failure)) pure

-- | runs one pass and discards its statistics after checking for failure.
pass' :: Show e => (CModule -> Either e (CModule, stats)) -> String -> CModule -> IO CModule
pass' run name cmodule = stage name (fmap fst (run cmodule))

-- | lowers and specializes one lir module before later lcnf passes.
optimizeToWorkers :: LModule -> IO (CModule, WorkerWrapperStats)
optimizeToWorkers lir = do
    lowered <- stage "lowering" (lowerLIR lir)
    specialized <-
        foldM
            (\cmodule (name, step) -> step name cmodule)
            lowered
            [ ("closure conversion", \name -> stage name . closureConvert)
            , ("simplification", pass' simplifyLCNF)
            , ("call preparation", \name -> stage name . prepareCalls)
            , ("dictionary specialization", pass' specializeDictionaries)
            ]
    stage "worker specialization" (workerWrapperLCNF specialized)

-- | optimizes one entry point, removes unreachable code, and inserts counts.
finishCounted :: Identifier -> CModule -> IO (CModule, CModule)
finishCounted mainName workers = do
    optimized <-
        foldM
            (\cmodule (name, step) -> step name cmodule)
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
    assert (lintRC counted == Right ()) "the counted module passes the RC lint"
    pure (reachable, counted)

-- | evaluates one lcnf entry point and requires an integer result.
evaluateLCNF :: Identifier -> CModule -> Either String Integer
evaluateLCNF mainName cmodule = case evalLCNF cmodule mainName [] of
    Right (CValLit (LitInt value)) -> Right value
    other -> Left ("LCNF returned " ++ show other)

-- | simulates one entry point with the supplied heap options.
simulateOnce :: HeapOptions -> CModule -> Identifier -> Either String (Integer, HeapStats)
simulateOnce options counted mainName = case simulateHeap options counted mainName [] of
    Right result -> case heapValue result of
        CValLit (LitInt value) -> Right (value, heapStats result)
        other -> Left ("the heap simulator returned " ++ show other)
    Left failure -> Left ("the heap simulator failed: " ++ show failure)

-- | simulates one entry point with ordinary and forced sharing.
simulateBoth :: CModule -> Identifier -> (Either String (Integer, HeapStats), Either String (Integer, HeapStats))
simulateBoth counted mainName =
    (simulateOnce defaultHeapOptions counted mainName, simulateOnce defaultHeapOptions{heapForceShared = True} counted mainName)

-- | builds and runs one native module with ordinary and forced sharing.
runNative :: FilePath -> FilePath -> CModule -> IO (Either String Integer, Either String Integer)
runNative llvmPath binaryPath counted = do
    llvm <- either (fail . ("native differential LLVM failed: " ++) . show) pure (renderLLVM counted)
    TextIO.writeFile llvmPath llvm
    opt <- requireTool "opt"
    clang <- requireTool "clang"
    (verifyCode, verifyOut, verifyErr) <-
        readCreateProcessWithExitCode (proc opt ["-passes=verify", "-disable-output", llvmPath]) ""
    assert (verifyCode == ExitSuccess) ("native differential LLVM verifies: " ++ verifyOut ++ verifyErr)
    (buildCode, buildOut, buildErr) <-
        readCreateProcessWithExitCode
            (proc clang ["-O2", "-DAMB_DEBUG", "-Irts", "test/native_differential_harness.c", "rts/amb_rts.c", llvmPath, "-lm", "-o", binaryPath])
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
    pure (nativeNormal, nativeForced)

-- | removes one generated artifact when it exists.
removeIfPresent :: FilePath -> IO ()
removeIfPresent path = doesFileExist path >>= \exists -> when exists (removeFile path)

-- | finds a required native tool or fails with its name.
requireTool :: String -> IO FilePath
requireTool name = do
    found <- findExecutable name
    maybe (fail (name ++ " is required for native differential tests")) pure found
