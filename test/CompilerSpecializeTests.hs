{-# LANGUAGE OverloadedStrings #-}

{-
author: Walter Linhares
created: 2026-12-08
modified: 2026-12-18
-}

module CompilerSpecializeTests (testCompilerSpecialize) where

import AST (Identifier (..), Literal (..), PrimOp (..))
import Compiler.LCNF
import Compiler.LCNF.Calls (prepareCalls)
import Compiler.LCNF.Eval (CValue (..), LCNFEvalError (..), evalLCNF)
import Compiler.LCNF.Inline (inlineLCNF)
import Compiler.LCNF.Lint (LCNFLintError (..))
import Compiler.LCNF.Ownership (insertReferenceCounts)
import Compiler.LCNF.RC (lintRC)
import Compiler.LCNF.Simplify (simplifyLCNF)
import Compiler.LCNF.Specialize (SpecializeError (..), SpecializeStats (..), specializeDictionaries)
import Compiler.LIR (LPrimOp (..))
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text
import Support (assert)

var :: Int -> VarId
var = VarId

param :: Int -> Param
param n = Param (var n) RBoxed False

local :: Int -> Arg
local = AVar . var

lit :: Integer -> Arg
lit = ALit . LitInt

ident :: String -> Identifier
ident = Identifier . Text.pack

falseTag, trueTag, dictTag, otherDictTag, tripleTag :: CtorTag
falseTag = CtorTag 0 (Identifier "False") 0 True
trueTag = CtorTag 1 (Identifier "True") 0 True
dictTag = CtorTag 0 (Identifier "Dict") 1 False
otherDictTag = CtorTag 1 (Identifier "OtherDict") 1 False
tripleTag = CtorTag 0 (Identifier "Triple") 3 False

declaration :: String -> [Param] -> Code -> FunDecl
declaration name params body = FunDecl (ident name) params RBoxed body False Small 0

withDictionaries :: Int -> FunDecl -> FunDecl
withDictionaries count function = function{funDictArity = count}

moduleOf :: [FunDecl] -> CModule
moduleOf declarations =
    CModule
        { cmoduleConstructors = Map.fromList [(ctorName t, t) | t <- [falseTag, trueTag, dictTag, otherDictTag, tripleTag]]
        , cmoduleDeclarations = Map.fromList [(funName d, d) | d <- declarations]
        }

returning :: Int -> Code
returning = CReturn . local

prim :: PrimOp -> [Arg] -> LetVal
prim op = LValPrim (LPrimPure op)

-- | a dictionary is a constructor holding the equality method.
eqIntMethod, instanceEqInt, instanceEqInt2, eqSel, equal :: FunDecl
eqIntMethod = declaration "eqIntMethod" [param 0, param 1] (CLet (param 2) (prim IntEq [local 0, local 1]) (returning 2))
instanceEqInt = declaration "instanceEqInt" [] (CLet (param 0) (LValPap (ident "eqIntMethod") []) (CLet (param 1) (LValCtor dictTag [local 0]) (returning 1)))
instanceEqInt2 = declaration "instanceEqInt2" [] (CLet (param 0) (LValPap (ident "eqIntMethod") []) (CLet (param 1) (LValCtor dictTag [local 0]) (returning 1)))
eqSel = declaration "eqSel" [param 0] (CLet (param 1) (LValProj 0 (var 0)) (returning 1))
equal =
    withDictionaries 1 $
        declaration
            "equal"
            [param 0, param 1, param 2]
            (CLet (param 3) (LValDirect (ident "eqSel") [local 0]) (CLet (param 4) (LValApp (var 3) [local 1, local 2]) (returning 4)))

base :: [FunDecl]
base = [eqIntMethod, instanceEqInt, instanceEqInt2, eqSel, equal]

prepared :: [FunDecl] -> Maybe CModule
prepared = either (const Nothing) Just . prepareCalls . moduleOf

specialized :: [FunDecl] -> Maybe (CModule, SpecializeStats)
specialized declarations = do
    cmodule <- prepared declarations
    either (const Nothing) Just (specializeDictionaries cmodule)

declOf :: CModule -> String -> Maybe FunDecl
declOf cmodule name = Map.lookup (ident name) (cmoduleDeclarations cmodule)

bodyOf :: CModule -> String -> Maybe Code
bodyOf cmodule name = funBody <$> declOf cmodule name

values :: Code -> [LetVal]
values code = case code of
    CLet _ value rest -> value : values rest
    CLetRec bindings rest -> map snd bindings ++ values rest
    CJoin _ _ rhs body -> values rhs ++ values body
    CCase _ alternatives -> concat [values body | alternative <- alternatives, let body = altBody alternative]
    CInc _ rest -> values rest
    CDec _ rest -> values rest
    _ -> []
  where
    altBody alternative = case alternative of
        AltCtor _ _ body -> body
        AltLit _ body -> body
        AltDefault body -> body

directTargets :: Code -> [Identifier]
directTargets code = [target | LValDirect target _ <- values code]

stats :: Int -> Int -> Int -> Int -> SpecializeStats
stats = SpecializeStats

number :: Integer -> CValue
number = CValLit . LitInt

boolean :: Bool -> CValue
boolean flag = CValCon (if flag then trueTag else falseTag) []

-- | inlining and simplification after specialization, as the compiler runs them.
optimized :: CModule -> Maybe CModule
optimized cmodule = do
    inlined <- fst <$> either (const Nothing) Just (inlineLCNF cmodule)
    simple <- fst <$> either (const Nothing) Just (simplifyLCNF inlined)
    ready <- either (const Nothing) Just (prepareCalls simple)
    fst <$> either (const Nothing) Just (simplifyLCNF ready)

testCompilerSpecialize :: IO ()
testCompilerSpecialize = do
    -- a constrained call at a known instance
    let caller =
            declaration
                "caller"
                [param 0, param 1]
                (CLet (param 2) (LValDirect (ident "instanceEqInt") []) (CLet (param 3) (LValDirect (ident "equal") [local 2, local 0, local 1]) (returning 3)))
    case (prepared (caller : base), specialized (caller : base)) of
        (Just before, Just (after, counts)) -> do
            assert (counts == stats 1 1 1 0) "one clone, one call, one dead dictionary binding"
            assert (bodyOf after "caller" == Just (CTailCall (ident "equal$dict0") [local 0, local 1])) "the call drops the dictionary"
            assert
                (fmap (\d -> (funParams d, funDictArity d, funIsGlobal d)) (declOf after "equal$dict0") == Just ([param 1, param 2], 0, False))
                "the clone keeps the ordinary parameters and no dictionary"
            let probes = [[number 1, number 1], [number 1, number 2]]
            assert (and [evalLCNF before (ident "caller") probe == evalLCNF after (ident "caller") probe | probe <- probes] && evalLCNF after (ident "caller") [number 1, number 1] == Right (boolean True)) "specialization keeps the meaning"
            case optimized after of
                Just final -> do
                    assert (maybe False (\d -> null [() | LValApp _ _ <- values (funBody d)]) (declOf final "equal$dict0")) "the specialized path has no dynamic method call"
                    assert (and [evalLCNF before (ident "caller") probe == evalLCNF final (ident "caller") probe | probe <- probes]) "the optimized path keeps the meaning"
                Nothing -> assert False "the specialized module optimizes"
            assert (specializeDictionaries after == Right (after, mempty)) "a second run changes nothing"
            assert (fmap fst (specialized (caller : base)) == Just after) "specialization is deterministic"
        _ -> assert False "the basic module specializes"
    testRest

testRest :: IO ()
testRest = do
    -- recursion reaches the clone
    let recursive =
            withDictionaries 1 $
                declaration
                    "rec"
                    [param 0, param 1]
                    ( CCase
                        (var 1)
                        [ AltLit (LitInt 0) (returning 1)
                        , AltDefault
                            ( CLet
                                (param 2)
                                (prim IntSub [local 1, lit 1])
                                (CLet (param 3) (LValDirect (ident "rec") [local 0, local 2]) (CLet (param 4) (prim IntAdd [local 3, lit 1]) (returning 4)))
                            )
                        ]
                    )
        recCaller = declaration "recCaller" [] (CLet (param 0) (LValDirect (ident "instanceEqInt") []) (CLet (param 1) (LValDirect (ident "rec") [local 0, lit 3]) (returning 1)))
    case (prepared (recCaller : recursive : base), specialized (recCaller : recursive : base)) of
        (Just before, Just (after, counts)) -> do
            assert (counts == stats 1 2 2 0) "the recursive call reuses the cached clone"
            assert (fmap (directTargets . funBody) (declOf after "rec$dict0") == Just [ident "rec$dict0"]) "the clone calls itself"
            assert (evalLCNF before (ident "recCaller") [] == evalLCNF after (ident "recCaller") [] && evalLCNF after (ident "recCaller") [] == Right (number 3)) "recursion keeps the meaning"
        _ -> assert False "the recursive module specializes"

    -- two dictionaries, order preserved
    let pairEq =
            withDictionaries 2 $
                declaration
                    "pairEq"
                    [param 0, param 1, param 2, param 3]
                    ( CLet
                        (param 4)
                        (LValDirect (ident "eqSel") [local 0])
                        (CLet (param 5) (LValDirect (ident "eqSel") [local 1]) (CLet (param 6) (LValApp (var 4) [local 2, local 3]) (CLet (param 7) (LValApp (var 5) [local 2, local 3]) (returning 6))))
                    )
        twoCaller =
            declaration
                "twoCaller"
                [param 0, param 1]
                ( CLet
                    (param 2)
                    (LValDirect (ident "instanceEqInt") [])
                    (CLet (param 3) (LValDirect (ident "instanceEqInt2") []) (CLet (param 4) (LValDirect (ident "pairEq") [local 2, local 3, local 0, local 1]) (returning 4)))
                )
    case specialized (twoCaller : pairEq : base) of
        Just (after, counts) -> do
            assert (counts == stats 1 1 2 0) "two dictionaries are dropped at once"
            assert (bodyOf after "twoCaller" == Just (CTailCall (ident "pairEq$dict0") [local 0, local 1])) "the ordinary arguments keep their order"
            assert (fmap funParams (declOf after "pairEq$dict0") == Just [param 2, param 3]) "the clone keeps the ordinary parameters"
        Nothing -> assert False "the two-dictionary module specializes"

    -- nested recipes
    let listMethod =
            withDictionaries 1 $
                declaration
                    "listEqMethod"
                    [param 0, param 1, param 2]
                    (CLet (param 3) (LValDirect (ident "eqSel") [local 0]) (CLet (param 4) (LValApp (var 3) [local 1, local 2]) (returning 4)))
        instanceList =
            withDictionaries 1 $
                declaration
                    "instanceEqList"
                    [param 0]
                    (CLet (param 1) (LValPap (ident "listEqMethod") [local 0]) (CLet (param 2) (LValCtor dictTag [local 1]) (returning 2)))
        nestedCaller =
            declaration
                "nestedCaller"
                [param 0, param 1]
                ( CLet
                    (param 2)
                    (LValDirect (ident "instanceEqInt") [])
                    (CLet (param 3) (LValDirect (ident "instanceEqList") [local 2]) (CLet (param 4) (LValDirect (ident "equal") [local 3, local 0, local 1]) (returning 4)))
                )
        nested = nestedCaller : listMethod : instanceList : base
    case (prepared nested, specialized nested) of
        (Just before, Just (after, counts)) -> do
            assert (counts == stats 3 3 2 0) "an instance builder and its consumers are all specialized"
            assert (all (\name -> declOf after name /= Nothing) ["instanceEqList$dict0", "equal$dict0", "listEqMethod$dict0"]) "the nested clones exist"
            assert (bodyOf after "nestedCaller" == Just (CTailCall (ident "equal$dict0") [local 0, local 1])) "the nested key resolves to one clone"
            assert (and [evalLCNF before (ident "nestedCaller") probe == evalLCNF after (ident "nestedCaller") probe | probe <- [[number 1, number 1], [number 1, number 2]]]) "nested specialization keeps the meaning"
        _ -> assert False "the nested module specializes"

    -- shared and distinct keys
    let sites =
            declaration
                "sites"
                [param 0, param 1]
                ( CLet
                    (param 2)
                    (LValDirect (ident "instanceEqInt") [])
                    ( CLet
                        (param 3)
                        (LValDirect (ident "equal") [local 2, local 0, local 1])
                        ( CLet
                            (param 4)
                            (LValDirect (ident "instanceEqInt") [])
                            ( CLet
                                (param 5)
                                (LValDirect (ident "equal") [local 4, local 0, local 1])
                                ( CLet
                                    (param 6)
                                    (LValDirect (ident "instanceEqInt2") [])
                                    (CLet (param 7) (LValDirect (ident "equal") [local 6, local 0, local 1]) (CLet (param 8) (LValCtor tripleTag [local 3, local 5, local 7]) (returning 8)))
                                )
                            )
                        )
                    )
                )
    case specialized (sites : base) of
        Just (after, counts) -> do
            assert (counts == stats 2 3 3 0) "equal keys share a clone and distinct keys do not"
            assert (fmap (directTargets . funBody) (declOf after "sites") == Just [ident "equal$dict0", ident "equal$dict0", ident "equal$dict1"]) "the clones are named in order"
        Nothing -> assert False "the shared module specializes"

    -- partial applications
    let papCaller = declaration "papCaller" [] (CLet (param 0) (LValDirect (ident "instanceEqInt") []) (CLet (param 1) (LValPap (ident "equal") [local 0]) (returning 1)))
        unknown = declaration "unknown" [param 0] (CLet (param 1) (LValPap (ident "equal") [local 0]) (returning 1))
        shortPap = declaration "shortPap" [] (CLet (param 0) (LValDirect (ident "instanceEqInt") []) (CLet (param 1) (LValPap (ident "pairEq") [local 0]) (returning 1)))
    case specialized (papCaller : unknown : shortPap : pairEq : base) of
        Just (after, counts) -> do
            assert (bodyOf after "papCaller" == Just (CLet (param 0) (LValDirect (ident "instanceEqInt") []) (CLet (param 1) (LValPap (ident "equal$dict0") []) (returning 1))) && counts == stats 1 1 0 0) "a partial application drops its dictionary captures but keeps their evidence"
            assert (bodyOf after "unknown" == Just (CLet (param 1) (LValPap (ident "equal") [local 0]) (returning 1))) "an unknown dictionary is left alone"
            assert (bodyOf after "shortPap" == Just (CLet (param 0) (LValDirect (ident "instanceEqInt") []) (CLet (param 1) (LValPap (ident "pairEq") [local 0]) (returning 1)))) "too few captures are left alone"
        Nothing -> assert False "the partial application module specializes"

    -- a failing dictionary builder still fails when the partial application is built
    let failing = declaration "failing" [] CUnreachable
        strictCaller = declaration "strictCaller" [] (CLet (param 0) (LValDirect (ident "failing") []) (CLet (param 1) (LValPap (ident "equal") [local 0]) (returning 1)))
        strictModule = strictCaller : failing : base
    case (prepared strictModule, specialized strictModule) of
        (Just before, Just (after, counts)) -> do
            assert (counts == stats 1 1 0 0 && fmap (directTargets . funBody) (declOf after "strictCaller") == Just [ident "failing"]) "the failing evidence call stays"
            assert (evalLCNF before (ident "strictCaller") [] == Left LCNFUnreachableReached && evalLCNF after (ident "strictCaller") [] == Left LCNFUnreachableReached) "specialization keeps the failure at construction"
        _ -> assert False "the strictness module specializes"

    -- bounds
    let mk = declaration "mk" [param 0, param 1] (returning 0)
        depthCaller =
            declaration
                "depthCaller"
                [param 0, param 1]
                ( CLet
                    (param 2)
                    (LValDirect (ident "instanceEqInt") [])
                    ( CLet
                        (param 3)
                        (LValDirect (ident "mk") [local 2, local 2])
                        ( CLet
                            (param 4)
                            (LValDirect (ident "mk") [local 3, local 3])
                            ( CLet
                                (param 5)
                                (LValDirect (ident "mk") [local 4, local 4])
                                ( CLet
                                    (param 6)
                                    (LValDirect (ident "mk") [local 5, local 5])
                                    ( CLet
                                        (param 7)
                                        (LValDirect (ident "equal") [local 5, local 0, local 1])
                                        (CLet (param 8) (LValDirect (ident "equal") [local 6, local 0, local 1]) (CLet (param 9) (LValCtor dictTag [local 7]) (CReturn (lit 0))))
                                    )
                                )
                            )
                        )
                    )
                )
    case specialized (depthCaller : mk : base) of
        Just (_, counts) -> assert (counts == stats 1 1 0 1) "a shape of depth five is skipped and one of depth four is specialized"
        Nothing -> assert False "the depth module specializes"
    let instances count = [declaration ("inst" ++ show k) [] (CLet (param 0) (LValPap (ident "eqIntMethod") []) (CLet (param 1) (LValCtor dictTag [local 0]) (returning 1))) | k <- [0 .. count - 1 :: Int]]
        manyKeys =
            declaration
                "manyKeys"
                [param 0, param 1]
                ( foldr
                    (\k inner -> CLet (param (2 + 2 * k)) (LValDirect (ident ("inst" ++ show k)) []) (CLet (param (3 + 2 * k)) (LValDirect (ident "equal") [local (2 + 2 * k), local 0, local 1]) inner))
                    (CReturn (lit 0))
                    [0 .. 16]
                )
    case specialized (manyKeys : instances 17 ++ base) of
        Just (after, counts) -> do
            assert (counts == stats 16 16 16 1) "at most sixteen clones per target"
            assert (length [() | name <- Map.keys (cmoduleDeclarations after), "equal$dict" `Text.isPrefixOf` unIdentifier name] == 16) "sixteen clones of the target exist"
        Nothing -> assert False "the per-target module specializes"
    let copies = [equal{funName = ident ("equalCopy" ++ show t)} | t <- [0 .. 8 :: Int]]
        everywhere =
            declaration
                "everywhere"
                [param 0, param 1]
                ( foldr
                    ( \(t, k) inner ->
                        CLet (param (100 + 20 * t + k)) (LValDirect (ident ("equalCopy" ++ show t)) [local (2 + k), local 0, local 1]) inner
                    )
                    (CReturn (lit 0))
                    [(t, k) | t <- [0 .. 8 :: Int], k <- [0 .. 14 :: Int]]
                    `withInstances` 15
                )
        withInstances body count = foldr (\k inner -> CLet (param (2 + k)) (LValDirect (ident ("inst" ++ show k)) []) inner) body [0 .. count - 1 :: Int]
    case specialized (everywhere : instances 15 ++ copies ++ base) of
        Just (after, counts) -> do
            assert (counts == stats 128 128 8 7) "at most 128 clones in a module"
            assert (length [() | name <- Map.keys (cmoduleDeclarations after), "$dict" `Text.isInfixOf` unIdentifier name] == 128) "exactly 128 clones exist"
        Nothing -> assert False "the module-wide module specializes"

    testConstructorEvidence

    -- validation
    let broken = (declaration "broken" [param 0] (returning 0)){funDictArity = 2}
        negative = (declaration "negative" [param 0] (returning 0)){funDictArity = -1}
    assert (specializeDictionaries (moduleOf [broken]) == Left (SpecializeInvalid [LCNFInvalidDictionaryArity (ident "broken") 2 1])) "a dictionary arity beyond the parameters is rejected"
    assert (specializeDictionaries (moduleOf [negative]) == Left (SpecializeInvalid [LCNFInvalidDictionaryArity (ident "negative") (-1) 1])) "a negative dictionary arity is rejected"

-- | dictionaries assembled directly by constructors.
testConstructorEvidence :: IO ()
testConstructorEvidence = do
    let methodBuilder = declaration "methodBuilder" [] (CLet (param 0) (LValPap (ident "eqIntMethod") []) (returning 0))
        failing = declaration "failing" [] CUnreachable
        helpers = methodBuilder : failing : base
        evidence builder start tag =
            \rest -> CLet (param start) (LValDirect (ident builder) []) (CLet (param (start + 1)) (LValCtor tag [local start]) rest)
        single =
            declaration
                "single"
                [param 0, param 1]
                (evidence "methodBuilder" 2 dictTag (CLet (param 4) (LValDirect (ident "equal") [local 3, local 0, local 1]) (returning 4)))
        probes = [[number 1, number 1], [number 1, number 2]]
        isCtor value = case value of
            LValCtor _ _ -> True
            _ -> False
    case (prepared (single : helpers), specialized (single : helpers)) of
        (Just before, Just (after, counts)) -> do
            assert (counts == stats 1 1 2 0) "a constructor dictionary is specialized and both evidence bindings are removed"
            assert (bodyOf after "single" == Just (CTailCall (ident "equal$dict0") [local 0, local 1])) "the call drops the constructor dictionary"
            assert
                ( case fmap (take 2 . values . funBody) (declOf after "equal$dict0") of
                    Just [LValDirect builder [], LValCtor tag [AVar _]] -> builder == ident "methodBuilder" && tag == dictTag
                    _ -> False
                )
                "the clone rebuilds the method and then the constructor"
            assert (and [evalLCNF before (ident "single") probe == evalLCNF after (ident "single") probe | probe <- probes] && evalLCNF after (ident "single") [number 1, number 1] == Right (boolean True)) "the meaning is kept"
            assert (fmap (\final -> maybe False (null . filter isApplication . values . funBody) (declOf final "equal$dict0")) (optimized after) == Just True) "optimization leaves no dynamic method call"
            assert (specializeDictionaries after == Right (after, mempty)) "a second run changes nothing"
            assert (fmap fst (specialized (single : helpers)) == Just after) "specialization is deterministic"
            case insertReferenceCounts after of
                Right counted -> assert (lintRC counted == Right ()) "the counted constructor specialization passes the RC lint"
                Left failure -> assert False (show failure)
        _ -> assert False "the constructor dictionary module specializes"

    -- sharing by shape: the same tag shares, another tag does not
    let shared =
            declaration
                "shared"
                [param 0, param 1]
                ( evidence
                    "methodBuilder"
                    2
                    dictTag
                    ( CLet
                        (param 4)
                        (LValDirect (ident "equal") [local 3, local 0, local 1])
                        ( evidence
                            "methodBuilder"
                            5
                            dictTag
                            ( CLet
                                (param 7)
                                (LValDirect (ident "equal") [local 6, local 0, local 1])
                                ( evidence
                                    "methodBuilder"
                                    8
                                    otherDictTag
                                    (CLet (param 10) (LValDirect (ident "equal") [local 9, local 0, local 1]) (CLet (param 11) (LValCtor tripleTag [local 4, local 7, local 10]) (returning 11)))
                                )
                            )
                        )
                    )
                )
    case specialized (shared : helpers) of
        Just (after, counts) -> do
            assert (counts == stats 2 3 6 0) "equal shapes share a clone and another constructor tag gets its own"
            assert (fmap (directTargets . funBody) (declOf after "shared") == Just [ident "equal$dict0", ident "equal$dict0", ident "equal$dict1"]) "the clones are named in order"
        Nothing -> assert False "the shared constructor module specializes"

    -- nested constructors and the depth bound
    let chain count =
            declaration
                "chain"
                [param 0, param 1]
                ( CLet
                    (param 2)
                    (LValDirect (ident "methodBuilder") [])
                    ( foldr
                        (\k inner -> CLet (param (3 + k)) (LValCtor dictTag [local (2 + k)]) inner)
                        (CLet (param (3 + count)) (LValDirect (ident "equal") [local (2 + count), local 0, local 1]) (returning (3 + count)))
                        [0 .. count - 1]
                    )
                )
    case specialized (chain 3 : helpers) of
        Just (after, counts) -> do
            assert (counts == stats 1 1 4 0) "a chain of three constructors over a call has depth four and is specialized"
            assert (fmap (length . filter isCtor . values . funBody) (declOf after "equal$dict0") == Just 3) "the clone rebuilds every constructor"
            assert
                ( case fmap (take 4 . values . funBody) (declOf after "equal$dict0") of
                    Just (LValDirect _ [] : rest) -> all isCtor (take 3 rest)
                    _ -> False
                )
                "children are rebuilt before their parents"
        Nothing -> assert False "the nested constructor module specializes"
    case specialized (chain 4 : helpers) of
        Just (after, counts) -> assert (counts == stats 0 0 0 1 && fmap (`bodyOf` "chain") (prepared (chain 4 : helpers)) == Just (bodyOf after "chain")) "a constructor chain of depth five is skipped and unchanged"
        Nothing -> assert False "the deep constructor module is accepted"

    -- an unknown field is not a recipe
    let unknownField = declaration "unknownField" [param 0, param 1, param 2] (CLet (param 3) (LValCtor dictTag [local 2]) (CLet (param 4) (LValDirect (ident "equal") [local 3, local 0, local 1]) (returning 4)))
    case (prepared (unknownField : helpers), specialized (unknownField : helpers)) of
        (Just before, Just (after, counts)) -> assert (counts == mempty && after == before) "a constructor with an unknown field is left byte-for-byte alone"
        _ -> assert False "the unknown-field module specializes"

    -- aliases of a constructor recipe
    let aliased =
            declaration
                "aliased"
                [param 0, param 1]
                ( evidence
                    "methodBuilder"
                    2
                    dictTag
                    (CLet (param 4) (LValArg (local 3)) (CLet (param 5) (LValDirect (ident "equal") [local 4, local 0, local 1]) (returning 5)))
                )
    case specialized (aliased : helpers) of
        Just (after, counts) -> assert (counts == stats 1 1 3 0 && bodyOf after "aliased" == Just (CTailCall (ident "equal$dict0") [local 0, local 1])) "an alias of a constructor recipe is recognized and removed"
        Nothing -> assert False "the alias module specializes"

    -- a partial application keeps its constructor evidence
    let papped = declaration "papped" [] (evidence "methodBuilder" 0 dictTag (CLet (param 2) (LValPap (ident "equal") [local 1]) (returning 2)))
        failingPap = declaration "failingPap" [] (evidence "failing" 0 dictTag (CLet (param 2) (LValPap (ident "equal") [local 1]) (returning 2)))
    case (prepared (failingPap : papped : helpers), specialized (failingPap : papped : helpers)) of
        (Just before, Just (after, counts)) -> do
            assert (counts == stats 2 2 0 0) "both partial applications are redirected to their own clones without removing evidence"
            assert (fmap (length . filter isCtor . values . funBody) (declOf after "papped") == Just 1 && fmap (length . directTargets . funBody) (declOf after "papped") == Just 1) "the evidence stays at the partial application"
            assert (evalLCNF before (ident "failingPap") [] == Left LCNFUnreachableReached && evalLCNF after (ident "failingPap") [] == Left LCNFUnreachableReached) "a failing builder still fails when the partial application is built"
        _ -> assert False "the partial application constructor module specializes"

    testPartialApplicationEvidence

    -- malformed input
    let badArity = declaration "badArity" [] (CLet (param 0) (LValCtor dictTag []) (returning 0))
    assert (case specializeDictionaries (moduleOf [badArity]) of Left (SpecializeInvalid (_ : _)) -> True; _ -> False) "a constructor of the wrong arity is rejected by lint"
  where
    isApplication value = case value of
        LValApp _ _ -> True
        _ -> False

-- | dictionary evidence assembled by partial applications.
testPartialApplicationEvidence :: IO ()
testPartialApplicationEvidence = do
    let failing = declaration "failing" [] CUnreachable
        capturing = declaration "capturing" [param 0, param 1] (returning 0)
        otherMethod = eqIntMethod{funName = ident "otherMethod"}
        recursive =
            withDictionaries 1 $
                declaration
                    "rec"
                    [param 0, param 1]
                    ( CCase
                        (var 1)
                        [ AltLit (LitInt 0) (returning 1)
                        , AltDefault
                            ( CLet
                                (param 2)
                                (prim IntSub [local 1, lit 1])
                                (CLet (param 3) (LValDirect (ident "rec") [local 0, local 2]) (CLet (param 4) (prim IntAdd [local 3, lit 1]) (returning 4)))
                            )
                        ]
                    )
        helpers = failing : capturing : otherMethod : recursive : base
        probes = [[number 1, number 1], [number 1, number 2]]
        isPap value = case value of
            LValPap _ _ -> True
            _ -> False
        isCtor value = case value of
            LValCtor _ _ -> True
            _ -> False
        isApplication value = case value of
            LValApp _ _ -> True
            _ -> False
        -- x = 0, y = 1; a PAP of a method, then a dictionary around it, then the call
        direct =
            declaration
                "direct"
                [param 0, param 1]
                ( CLet
                    (param 2)
                    (LValPap (ident "eqIntMethod") [])
                    (CLet (param 3) (LValCtor dictTag [local 2]) (CLet (param 4) (LValDirect (ident "equal") [local 3, local 0, local 1]) (returning 4)))
                )
    case (prepared (direct : helpers), specialized (direct : helpers)) of
        (Just before, Just (after, counts)) -> do
            assert (counts == stats 1 1 2 0) "a dictionary built from a partial application is specialized and both evidence bindings are removed"
            assert (bodyOf after "direct" == Just (CTailCall (ident "equal$dict0") [local 0, local 1])) "the call drops the dictionary"
            assert
                ( case fmap (take 2 . values . funBody) (declOf after "equal$dict0") of
                    Just [LValPap method [], LValCtor tag [AVar _]] -> method == ident "eqIntMethod" && tag == dictTag
                    _ -> False
                )
                "the clone rebuilds the partial application and then the constructor"
            assert (and [evalLCNF before (ident "direct") probe == evalLCNF after (ident "direct") probe | probe <- probes] && evalLCNF after (ident "direct") [number 1, number 1] == Right (boolean True)) "the meaning is kept"
            assert (fmap (\final -> maybe False (null . filter isApplication . values . funBody) (declOf final "equal$dict0")) (optimized after) == Just True) "optimization leaves no dynamic method call"
            assert (specializeDictionaries after == Right (after, mempty) && fmap fst (specialized (direct : helpers)) == Just after) "the result is idempotent and deterministic"
            case insertReferenceCounts after of
                Right counted -> assert (lintRC counted == Right ()) "the counted partial-application specialization passes the RC lint"
                Left failure -> assert False (show failure)
        _ -> assert False "the partial-application dictionary module specializes"

    -- nested shapes: a captured recipe, and the depth bound
    let nested count =
            declaration
                "nested"
                [param 0, param 1]
                ( CLet
                    (param 2)
                    (LValPap (ident "eqIntMethod") [])
                    ( foldr
                        (\k inner -> CLet (param (3 + k)) (if even k then LValPap (ident "capturing") [local (2 + k)] else LValCtor dictTag [local (2 + k)]) inner)
                        (CLet (param (3 + count)) (LValDirect (ident "equal") [local (2 + count), local 0, local 1]) (returning (3 + count)))
                        [0 .. count - 1]
                    )
                )
    case specialized (nested 3 : helpers) of
        Just (after, counts) -> do
            assert (counts == stats 1 1 4 0) "a shape of depth four mixing partial applications and constructors is specialized"
            assert
                ( case fmap (take 4 . values . funBody) (declOf after "equal$dict0") of
                    Just [LValPap first [], LValPap second [AVar _], LValCtor tag [AVar _], LValPap third [AVar _]] ->
                        (first, second, tag, third) == (ident "eqIntMethod", ident "capturing", dictTag, ident "capturing")
                    _ -> False
                )
                "children are rebuilt before their parents"
        Nothing -> assert False "the nested partial-application module specializes"
    case (prepared (nested 4 : helpers), specialized (nested 4 : helpers)) of
        (Just before, Just (after, counts)) -> assert (counts == stats 0 0 0 1 && bodyOf after "nested" == bodyOf before "nested") "a shape of depth five is skipped and unchanged"
        _ -> assert False "the deep partial-application module is accepted"

    -- shared and distinct shapes
    let site start method =
            \rest -> CLet (param start) (LValPap (ident method) []) (CLet (param (start + 1)) (LValCtor dictTag [local start]) (CLet (param (start + 2)) (LValDirect (ident "equal") [local (start + 1), local 0, local 1]) rest))
        sites = declaration "sites" [param 0, param 1] (site 2 "eqIntMethod" (site 5 "eqIntMethod" (site 8 "otherMethod" (CLet (param 11) (LValCtor tripleTag [local 4, local 7, local 10]) (returning 11)))))
    case specialized (sites : helpers) of
        Just (after, counts) -> do
            assert (counts == stats 2 3 6 0) "equal partial-application shapes share a clone and another target does not"
            assert (fmap (directTargets . funBody) (declOf after "sites") == Just [ident "equal$dict0", ident "equal$dict0", ident "equal$dict1"]) "the clones are named in order"
        Nothing -> assert False "the shared partial-application module specializes"

    -- an unknown capture is not a recipe
    let unknown =
            declaration
                "unknown"
                [param 0, param 1, param 2]
                ( CLet
                    (param 3)
                    (LValPap (ident "capturing") [local 2])
                    (CLet (param 4) (LValCtor dictTag [local 3]) (CLet (param 5) (LValDirect (ident "equal") [local 4, local 0, local 1]) (returning 5)))
                )
    case (prepared (unknown : helpers), specialized (unknown : helpers)) of
        (Just before, Just (after, counts)) -> assert (counts == mempty && after == before) "a partial application with an unknown capture is left byte-for-byte alone"
        _ -> assert False "the unknown-capture module specializes"

    -- aliases
    let aliased =
            declaration
                "aliased"
                [param 0, param 1]
                ( CLet
                    (param 2)
                    (LValPap (ident "eqIntMethod") [])
                    (CLet (param 3) (LValCtor dictTag [local 2]) (CLet (param 4) (LValArg (local 3)) (CLet (param 5) (LValDirect (ident "equal") [local 4, local 0, local 1]) (returning 5))))
                )
    case specialized (aliased : helpers) of
        Just (after, counts) -> assert (counts == stats 1 1 3 0 && bodyOf after "aliased" == Just (CTailCall (ident "equal$dict0") [local 0, local 1])) "an alias chain over a partial application is recognized and removed"
        Nothing -> assert False "the alias partial-application module specializes"

    -- a partial application of a dictionary consumer keeps its evidence, even a failing one
    let strict =
            declaration
                "strict"
                []
                ( CLet
                    (param 0)
                    (LValDirect (ident "failing") [])
                    (CLet (param 1) (LValPap (ident "capturing") [local 0]) (CLet (param 2) (LValCtor dictTag [local 1]) (CLet (param 3) (LValPap (ident "equal") [local 2]) (returning 3))))
                )
    case (prepared (strict : helpers), specialized (strict : helpers)) of
        (Just before, Just (after, counts)) -> do
            assert (counts == stats 1 1 0 0) "the partial application of the consumer is redirected without removing evidence"
            assert (fmap (\body -> (length (directTargets body), length (filter isPap (values body)), length (filter isCtor (values body)))) (declOf after "strict" >>= Just . funBody) == Just (1, 2, 1)) "the failing call, the evidence and the redirected partial application all stay"
            assert (evalLCNF before (ident "strict") [] == Left LCNFUnreachableReached && evalLCNF after (ident "strict") [] == Left LCNFUnreachableReached) "the failure still happens when the partial application is built"
        _ -> assert False "the strict partial-application module specializes"

    -- a method projected from a known dictionary is a direct call right after call preparation
    let projected =
            declaration
                "projected"
                [param 0, param 1]
                ( CLet
                    (param 2)
                    (LValPap (ident "eqIntMethod") [])
                    ( CLet
                        (param 3)
                        (LValCtor dictTag [local 2])
                        ( CLet
                            (param 4)
                            (LValProj 0 (var 3))
                            ( CLet
                                (param 5)
                                (LValApp (var 4) [local 0, local 1])
                                (CLet (param 6) (LValDirect (ident "equal") [local 3, local 0, local 1]) (CLet (param 7) (LValCtor tripleTag [local 5, local 6, local 6]) (returning 7)))
                            )
                        )
                    )
                )
        unprepared = moduleOf (projected : helpers)
    case (prepared (projected : helpers), specialized (projected : helpers)) of
        (Just ready, Just (after, counts)) -> do
            assert (maybe False (null . filter isApplication . values . funBody) (declOf ready "projected")) "the projected method call is direct right after preparation"
            assert (and [evalLCNF unprepared (ident "projected") probe == evalLCNF ready (ident "projected") probe && evalLCNF ready (ident "projected") probe == evalLCNF after (ident "projected") probe | probe <- probes]) "preparation and specialization keep the meaning"
            assert (createdDictionarySpecializations counts == 1 && rewrittenDictionaryCalls counts == 1) "constructor dictionary specialization still applies to the same dictionary"
        _ -> assert False "the projected-method module prepares and specializes"

    -- recursion through a partial-application dictionary uses the cache
    let recCaller =
            declaration
                "recCaller"
                []
                ( CLet
                    (param 0)
                    (LValPap (ident "eqIntMethod") [])
                    (CLet (param 1) (LValCtor dictTag [local 0]) (CLet (param 2) (LValDirect (ident "rec") [local 1, lit 3]) (returning 2)))
                )
    case (prepared (recCaller : helpers), specialized (recCaller : helpers)) of
        (Just before, Just (after, counts)) -> do
            assert (counts == stats 1 2 4 0) "the recursive call reuses the cached clone"
            assert (evalLCNF before (ident "recCaller") [] == evalLCNF after (ident "recCaller") [] && evalLCNF after (ident "recCaller") [] == Right (number 3)) "recursion keeps the meaning"
        _ -> assert False "the recursive partial-application module specializes"
