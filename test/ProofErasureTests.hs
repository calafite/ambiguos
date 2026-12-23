{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-23
module ProofErasureTests (testProofErasure) where

import AST (CaseBranch (..), Clause (..), Expression (..), GuardedRhs (..), Identifier (..), Literal (..), Pattern (..), Statement (..), UniverseLevel (..), Visibility (..), unIdentifier)
import Compiler.LIR (LConTag (..), LModule (..))
import Compiler.LIR.Erase (EraseError (..), ErasureClass (..), buildConstructorTable, classifyType, eraseSelectedDefinitions, reachableDefinitions)
import Compiler.LIR.Eval (LValue (..), evalModule)
import Compiler.LIR.Lint (lintModule)
import Core.Gate (verifyCoreContext)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import Evaluation.Strict (StrictErasure (..), StrictValue (..), evalStrictClosedErased, proofBinderMarker)
import Parser (parseProgram)
import Support (assert, defineOrDie, orFail)
import TypeChecker (Context, checkStatements, renderTypeDiagnostic)
import TypeChecker.ProofErasure (strictErasure)
import TypeChecker.Types (extendContextType)

{- | the declarations every probe builds on: propositions with one, two and
several constructors, a proposition with a data field fixed by its index, data
that carries proofs in its first, middle and last field, partial functions that
loop on a proof, and helpers that run code beside proof arguments.
-}
preamble :: Text
preamble =
    Text.unlines
        [ "data Choice :: Prop where"
        , "    LeftChoice :: Choice"
        , "    RightChoice :: Choice"
        , ""
        , "data Only :: Prop where"
        , "    MkOnly :: Only"
        , ""
        , "data Both :: Prop where"
        , "    MkBoth :: Choice -> Only -> Both"
        , ""
        , "data Holds :: Nat -> Prop where"
        , "    MkHolds :: (n :: Nat) -> Holds n"
        , ""
        , "data Sig :: Type where"
        , "    MkSig :: Nat -> Choice -> Sig"
        , ""
        , "data Pack :: Type where"
        , "    MkPack :: Choice -> Nat -> Choice -> Pack"
        , ""
        , "data Held :: Type where"
        , "    MkHeld :: Choice -> Bool -> Held"
        , ""
        , "isZeroNat :: Nat -> Bool"
        , "isZeroNat n = case n of"
        , "    Zero -> True"
        , "    Succ k -> False"
        , ""
        , "notBool :: Bool -> Bool"
        , "notBool b = case b of"
        , "    True -> False"
        , "    False -> True"
        , ""
        , "partial loopNat :: Nat -> Nat"
        , "loopNat n = loopNat n"
        , ""
        , "theLooper :: Choice"
        , "theLooper = case loopNat Zero of"
        , "    Zero -> LeftChoice"
        , "    Succ k -> LeftChoice"
        , ""
        , "partial spin :: Choice -> Choice"
        , "spin c = spin c"
        , ""
        , "partial spinOnly :: Only -> Only"
        , "spinOnly o = spinOnly o"
        , ""
        , "partial spinBoth :: Both -> Both"
        , "spinBoth b = spinBoth b"
        , ""
        , "argSpin :: Choice -> Nat -> Bool"
        , "argSpin c n = isZeroNat n"
        , ""
        , "spunBody :: Nat -> Nat"
        , "spunBody n = case spin (case loopNat n of { Zero -> LeftChoice; Succ k -> LeftChoice }) of"
        , "    x -> Zero"
        , ""
        , "polyArg :: {Q :: Prop} -> Q -> Nat -> Bool"
        , "polyArg q n = isZeroNat n"
        , ""
        , "sigNat :: Sig -> Nat"
        , "sigNat s = case s of"
        , "    MkSig n c -> n"
        , ""
        , "packMiddle :: Pack -> Nat"
        , "packMiddle p = case p of"
        , "    MkPack a n b -> n"
        , ""
        , "heldBool :: Held -> Bool"
        , "heldBool h = case h of"
        , "    MkHeld c b -> b"
        , ""
        , "useOnly :: Only -> Nat"
        , "useOnly o = case o of"
        , "    MkOnly -> Zero"
        , ""
        , "useBoth :: Both -> Nat"
        , "useBoth b = case b of"
        , "    MkBoth c o -> Succ Zero"
        , ""
        , "useAny :: Choice -> Nat"
        , "useAny c = case c of"
        , "    x -> Zero"
        , ""
        , "holdsNat :: (m :: Nat) -> Holds m -> Nat"
        , "holdsNat m h = case h of"
        , "    MkHolds n -> n"
        , ""
        , "theProof :: Choice"
        , "theProof = LeftChoice"
        , ""
        ]

{- | a guarded case beside a proof field and readers of the endpoint of run
evidence that take a proof first. the core has no form for a guard or for
matching the endpoint of an identity proof, so these are checked by the
elaborator alone, as the older regressions are.
-}
evidencePreamble :: Text
evidencePreamble =
    Text.unlines
        [ "guardOnData :: Sig -> Bool"
        , "guardOnData s = case s of"
        , "    MkSig n c | isZeroNat n -> True"
        , "    _ -> False"
        , ""
        , "reflValProof :: Choice -> Id Bool x y -> Bool"
        , "reflValProof c prf = case prf of { Refl _ endpoint -> endpoint }"
        , ""
        , "reflClauseProof :: Choice -> Id Bool x y -> Bool"
        , "reflClauseProof c (Refl _ endpoint) = endpoint"
        , ""
        ]

-- | programs whose run succeeds because no proof is ever evaluated.
acceptedRuns :: [(String, Text)]
acceptedRuns =
    [ ("a looping proof passed as an argument is not run", run "argSpin (spin LeftChoice) Zero")
    , ("a looping proof in the first field of data is not run", run "isZeroNat (sigNat (MkSig Zero (spin LeftChoice)))")
    , ("looping proofs around a data field are not run", run "isZeroNat (packMiddle (MkPack (spin LeftChoice) Zero (spin RightChoice)))")
    , ("a looping proof given to a written lambda is not run", run "(\\(c :: Choice) -> True) (spin LeftChoice)")
    , ("a case on the one constructor of a proposition needs no proof", run "isZeroNat (useOnly (spinOnly MkOnly))")
    , ("a case on a proposition with proof fields needs no proof", run "notBool (isZeroNat (useBoth (spinBoth (MkBoth LeftChoice MkOnly))))")
    , ("a variable pattern on a proof binds the erased proof", run "isZeroNat (useAny (spin LeftChoice))")
    , ("a proof defined by a global is not run", run "argSpin theProof Zero")
    , ("a diverging proof defined by a global is not run", run "argSpin theLooper Zero")
    , ("a diverging proof given to a function parameter is not run", run "argSpin (case loopNat Zero of { Zero -> LeftChoice; Succ k -> LeftChoice }) Zero")
    , ("a diverging proof of a proposition variable is not run", run "polyArg (case loopNat Zero of { Zero -> LeftChoice; Succ k -> LeftChoice }) Zero")
    , ("a diverging proof given to a proof function in a scrutinee is not run", run "isZeroNat (spunBody Zero)")
    , ("a diverging proof given to a proof function is not run", run "argSpin (spin (case loopNat Zero of { Zero -> LeftChoice; Succ k -> LeftChoice })) Zero")
    , ("a diverging proof in a data field is not run", run "isZeroNat (sigNat (MkSig Zero (case loopNat Zero of { Zero -> LeftChoice; Succ k -> LeftChoice })))")
    , ("a diverging proof given to a written lambda is not run", run "(\\(c :: Choice) -> True) (case loopNat Zero of { Zero -> LeftChoice; Succ k -> LeftChoice })")
    , ("a proof local to a where block is not run", "viaWhere :: Nat -> Bool\nviaWhere n = argSpin evidence n\n  where\n    evidence :: Choice\n    evidence = case loopNat Zero of { Zero -> LeftChoice; Succ k -> LeftChoice }\n\nokWhere :: Id Bool (viaWhere Zero) True\nokWhere = byRun (viaWhere Zero)\n")
    ]
  where
    run = okRun

-- | a run expected to be true, as a definition that claims it is true.
okRun :: Text -> Text
okRun expression = "okRun :: Id Bool (" <> expression <> ") True\nokRun = byRun (" <> expression <> ")\n"

-- | programs whose run is refused, with text the diagnostic must contain.
refusedRuns :: [(String, Text, Text)]
refusedRuns =
    [ ("data beside an erased proof still decides the answer", run "isZeroNat (sigNat (MkSig (Succ Zero) (spin LeftChoice)))", "did not evaluate to True")
    , ("a field after an erased proof is read at its own position", run "notBool (heldBool (MkHeld (spin LeftChoice) True))", "did not evaluate to True")
    , ("data cannot be read out of a proof", run "isZeroNat (holdsNat Zero (MkHolds Zero))", "cannot inspect an erased value")
    , ("a run that is false stays false beside a looping proof", run "argSpin (spin LeftChoice) (Succ Zero)", "did not evaluate to True")
    ]
  where
    run = badRun

-- | programs that read run evidence through a proof argument, refused with the text they must contain.
refusedEvidenceRuns :: [(String, Text, Text)]
refusedEvidenceRuns =
    [ ("a guard beside an erased field still reads the data", badRun "guardOnData (MkSig (Succ Zero) (spin LeftChoice))", "did not evaluate to True")
    , ("an erased endpoint is not read through a proof argument in a case", badRun "notBool (reflValProof LeftChoice (byRun True))", "did not evaluate to True")
    , ("an erased endpoint is not read through a proof argument in a clause", badRun "notBool (reflClauseProof LeftChoice (byRun True))", "did not evaluate to True")
    , ("an exhaustive match on an endpoint behind a proof argument", badRun "case reflValProof LeftChoice (byRun True) of { True -> False; False -> True }", "did not evaluate to True")
    ]

-- | a run expected to be false, as a definition that claims it is true.
badRun :: Text -> Text
badRun expression = "badRun :: Id Bool (" <> expression <> ") True\nbadRun = byRun (" <> expression <> ")\n"

{- | the closed attacks of the older regressions, with a proof carried along.
the first claim is false, so every later step must stay out of reach.
-}
voidChain :: Text
voidChain =
    Text.unlines
        [ "flipBool :: Bool -> Bool"
        , "flipBool b = case b of { True -> False; _ -> True }"
        , "reflIsLeft :: {x y :: Bool} -> (c :: Choice) -> (p :: Id Bool x y) -> Id Bool (reflValProof c p) x"
        , "reflIsLeft c p = case p of { Refl -> Refl }"
        , "flipCong :: {a b :: Bool} -> Id Bool a b -> Id Bool (flipBool a) (flipBool b)"
        , "flipCong p = case p of { Refl -> Refl }"
        , "trans :: {a b c :: Bool} -> Id Bool a b -> Id Bool b c -> Id Bool a c"
        , "trans p q = case q of { Refl -> p }"
        , "sym :: {a b :: Bool} -> Id Bool a b -> Id Bool b a"
        , "sym p = case p of { Refl -> Refl }"
        , "bad :: Id Bool (flipBool (reflValProof LeftChoice (byRun True))) True"
        , "bad = byRun (flipBool (reflValProof LeftChoice (byRun True)))"
        , "falseIsTrue :: Id Bool False True"
        , "falseIsTrue = trans (sym (flipCong (reflIsLeft LeftChoice (byRun True)))) bad"
        , "boom :: Void"
        , "boom = case falseIsTrue of {}"
        ]

-- | run every strict evaluator and compiler probe against a context that already has the prelude.
testProofErasure :: Context -> IO ()
testProofErasure preludeContext = do
    base <- defineOrDie preludeContext preamble
    assert (verifyCoreContext base == Right ()) "the erasure preamble passes the core"
    mapM_ (assertRun base) acceptedRuns
    mapM_ (assertRefused base) refusedRuns
    withEvidence <- defineOrDie base evidencePreamble
    mapM_ (assertRefused withEvidence) refusedEvidenceRuns
    _ <- defineOrDie withEvidence (okRun "guardOnData (MkSig Zero (spin LeftChoice))")
    assertVoidChain withEvidence
    testErasureTables base
    testEvaluatorSkips base
    testClassification base
    testCompiledBodies base

-- | assert that the elaborator accepts a run and the core agrees.
assertRun :: Context -> (String, Text) -> IO ()
assertRun base (label, source) = do
    updated <- defineOrDie base source
    assert (verifyCoreContext updated == Right ()) (label ++ ": the core rejected an accepted run")

-- | assert that the elaborator refuses a run with the expected text.
assertRefused :: Context -> (String, Text, Text) -> IO ()
assertRefused base (label, source, expected) = do
    statements <- orFail (label ++ " parse") (parseProgram source)
    case checkStatements base statements of
        Left diagnostic ->
            assert
                (expected `Text.isInfixOf` renderTypeDiagnostic Nothing Nothing diagnostic)
                (label ++ ": diagnostic does not mention " ++ Text.unpack expected ++ ": " ++ show diagnostic)
        Right _ -> assert False (label ++ ": the elaborator accepted the run")

-- | the chain that would give an empty type stops at its first false claim.
assertVoidChain :: Context -> IO ()
assertVoidChain base = do
    statements <- orFail "void chain parse" (parseProgram voidChain)
    case checkStatements base statements of
        Left diagnostic ->
            assert
                ("did not evaluate to True" `Text.isInfixOf` renderTypeDiagnostic Nothing Nothing diagnostic)
                ("the void chain stopped for the wrong reason: " ++ show diagnostic)
        Right _ -> assert False "the void chain was accepted"

-- | the questions the evaluator asks, answered from the declared sorts.
testErasureTables :: Context -> IO ()
testErasureTables base = do
    let erasure = strictErasure base
        name = Identifier
        isProofName = erasureNameIsProof erasure . name
    assert (isProofName "LeftChoice") "a constructor of a proposition is a proof"
    assert (isProofName "MkBoth") "a constructor of a proposition with fields is a proof"
    assert (isProofName "spin") "a function into a proposition is a proof"
    assert (isProofName "theProof") "a definition of a proposition is a proof"
    assert (not (isProofName "Zero")) "a constructor of data is not a proof"
    assert (not (isProofName "MkSig")) "a constructor holding a proof is still data"
    assert (not (isProofName "argSpin")) "a function that returns data is not a proof"
    assert (not (isProofName "isZeroNat")) "a function over data is not a proof"
    assert (not (isProofName "NoSuchName")) "an unknown name is not a proof"
    assert (erasureConstructorFields erasure (name "MkSig") == [False, True]) "the proof field of a pair is marked"
    assert (erasureConstructorFields erasure (name "MkPack") == [True, False, True]) "proof fields on both sides of data are marked"
    assert (erasureConstructorFields erasure (name "Succ") == [False]) "a data field is not marked"
    assert (erasureConstructorFields erasure (name "Just") == [False]) "a polymorphic field is not marked"
    assert (null (erasureConstructorFields erasure (name "NoSuchName"))) "an unknown constructor has no fields"
    let isProofConstructor = erasureProofConstructor erasure . name
    assert (isProofConstructor "MkOnly") "the one constructor of a proposition is erasable"
    assert (isProofConstructor "MkBoth") "a proposition whose fields are proofs is erasable"
    assert (not (isProofConstructor "MkHolds")) "a proposition with a data field is not erasable"
    assert (not (isProofConstructor "LeftChoice")) "one of two constructors is not erasable"
    assert (not (isProofConstructor "MkSig")) "data is not erasable"
    let variable = Variable . name
        isMarked domain = case erasureMarkProofs erasure (Lambda Explicit (name "x") (Just domain) (variable "x")) of
            Lambda _ _ written _ -> written == Just proofBinderMarker
            _ -> False
    assert (isMarked (variable "Choice")) "a proposition is a proof type"
    assert (isMarked (Pi Explicit (name "n") (variable "Nat") (variable "Choice"))) "a function into a proposition is a proof type"
    assert (isMarked (Application Explicit (variable "Holds") (variable "Zero"))) "a family of propositions is a proof type"
    assert (not (isMarked (variable "Nat"))) "data is not a proof type"
    assert (not (isMarked (variable "Sig"))) "data holding a proof is not a proof type"
    assert (not (isMarked (Universe (UFixed (-2))))) "the sort of propositions is not a proof type"
    assert (not (isMarked (Application Explicit (Application Explicit (Application Explicit Identity (variable "Bool")) (variable "True")) (variable "True")))) "identity stays a type until it moves to the proposition sort"
    assert (not (isMarked (Pi Explicit (name "c") (variable "Choice") (variable "Nat")))) "a function into data is not a proof type"
    let shadowed = extendContextType (name "LeftChoice") (variable "Nat") base
    assert (not (erasureNameIsProof (strictErasure shadowed) (name "LeftChoice"))) "a local binder that shadows a proof is not a proof"
    testMarking base

-- | the evaluator skips what the questions call a proof, and nothing else.
testEvaluatorSkips :: Context -> IO ()
testEvaluatorSkips base = do
    let erasure = strictErasure base
        name = Identifier
        variable = Variable . name
        apply function argument = Application Explicit function argument
        constructors = Set.fromList (map name ["Zero", "Succ", "MkSig", "MkOnly", "MkHolds", "LeftChoice", "True"])
        loop = name "loop"
        loopBody = Lambda Explicit (name "c") (Just (variable "Choice")) (apply (variable "loop") (variable "c"))
        definitions = Map.fromList [(loop, loopBody)]
        runWith erase = evalStrictClosedErased erase 50 definitions constructors
        proofCall = apply (variable "loop") (variable "LeftChoice")
        sigOf = apply (apply (variable "MkSig") (variable "Zero")) proofCall
    assert (fmap fst (runWith erasure (variable "LeftChoice")) == Right SValProof) "a proof constructor evaluates to the proof value"
    assert (fmap fst (runWith erasure sigOf) == Right (SValCon (Identifier "MkSig") [SValCon (Identifier "Zero") [], SValProof])) "a proof field holds the proof value"
    assert (either (const True) (const False) (runWith noErasure sigOf)) "without erasure the looping proof is evaluated and runs out of steps"
    let branch pattern body = CaseBranch pattern [GuardedRhs [] body] []
        caseOn scrutinee branches = Case scrutinee Nothing branches
        evaluates expression = fmap fst (runWith erasure expression)
        trueValue = SValCon (Identifier "True") []
    assert (evaluates (caseOn (variable "MkOnly") [branch (PatCon (name "MkOnly") []) (variable "True")]) == Right trueValue) "the one constructor of a proposition matches a proof"
    assert (evaluates (caseOn (variable "MkOnly") [branch PatWild (variable "True")]) == Right trueValue) "a wildcard matches a proof"
    assert (isFailure (evaluates (caseOn (variable "LeftChoice") [branch (PatCon (name "LeftChoice") []) (variable "True")]))) "one of two constructors never matches a proof"
    assert (isFailure (evaluates (caseOn (apply (variable "MkHolds") (variable "Zero")) [branch (PatCon (name "MkHolds") [PatVar (name "n")]) (variable "n")]))) "a data field is never read out of a proof"
    assert (isFailure (evaluates (caseOn (variable "MkOnly") [branch (PatLit (LitInt 0)) (variable "True")]))) "a literal never matches a proof"
    assert (isFailure (evaluates (caseOn (Universe (UFixed 0)) [branch PatWild (variable "True")]))) "a type is not matched even by a wildcard"
  where
    isFailure outcome = either (const True) (const False) outcome
    noErasure =
        StrictErasure
            { erasureNameIsProof = const False
            , erasureMarkProofs = id
            , erasureConstructorFields = const []
            , erasureProofConstructor = const False
            }

{- | the rewrite reads each written type in the scope around it.
a proposition variable bound by an earlier parameter marks the next one, a name
bound by a pattern marks nothing, and a local function written as clauses has
its parameters marked once compiled.
-}
testMarking :: Context -> IO ()
testMarking base = do
    let erasure = strictErasure base
        name = Identifier
        variable = Variable . name
        mark = erasureMarkProofs erasure
        domainOf lambda = case lambda of
            Lambda _ _ written _ -> written
            _ -> Nothing
        innerDomain lambda = case lambda of
            Lambda _ _ _ inner -> domainOf inner
            _ -> Nothing
        proposition = Lambda Implicit (name "Q") (Just (Universe (UFixed (-2)))) (Lambda Explicit (name "q") (Just (variable "Q")) (variable "q"))
        dataKind = Lambda Implicit (name "T") (Just (Universe (UFixed (-1)))) (Lambda Explicit (name "t") (Just (variable "T")) (variable "t"))
        patternBound = Case (variable "Zero") Nothing [CaseBranch (PatVar (name "Choice")) [GuardedRhs [] (Lambda Explicit (name "q") (Just (variable "Choice")) (variable "q"))] []]
        branchDomain expression = case expression of
            Case _ _ [CaseBranch _ [GuardedRhs [] lambda] _] -> domainOf lambda
            _ -> Nothing
        letting = Let (name "c") (Just (variable "Choice")) (variable "LeftChoice") (variable "c")
        localClauses =
            Case
                (variable "Zero")
                Nothing
                [ CaseBranch
                    PatWild
                    [GuardedRhs [] (variable "Zero")]
                    [FunctionDefinition False (name "pick") (Just (Pi Explicit (name "c") (variable "Choice") (variable "Nat"))) [Clause (name "pick") [PatVar (name "c")] [GuardedRhs [] (variable "Zero")] []]]
                ]
        pickDomain expression = case expression of
            Case _ _ [CaseBranch _ _ [Definition _ _ _ lambda]] -> domainOf lambda
            _ -> Nothing
    assert (innerDomain (mark proposition) == Just proofBinderMarker) "a variable of the proposition sort marks the parameter it types"
    assert (domainOf (mark proposition) == Just (Universe (UFixed (-2)))) "the proposition sort itself is not marked"
    assert (innerDomain (mark dataKind) == Just (variable "T")) "a variable of a data sort marks nothing"
    assert (branchDomain (mark patternBound) == Just (variable "Choice")) "a name bound by a pattern is never read as a proposition"
    assert (case mark letting of Let _ written _ _ -> written == Just proofBinderMarker; _ -> False) "a let that names a proposition is marked"
    assert (pickDomain (mark localClauses) == Just proofBinderMarker) "a local function written as clauses has its proof parameter marked"

-- | the compiler sorts types by their sort, not by their shape.
testClassification :: Context -> IO ()
testClassification base = do
    let name = Identifier
        variable = Variable . name
        classify = classifyType base
        propositionSort = Universe (UFixed (-2))
        scoped = extendContextType (name "P") propositionSort base
        dataScoped = extendContextType (name "a") (Universe (UFixed (-1))) base
    assert (classify (variable "Choice") == ErasedProof) "a proposition is an erased proof"
    assert (classify (variable "Only") == ErasedProof) "a proposition with one constructor is an erased proof"
    assert (classify (Application Explicit (variable "Holds") (variable "Zero")) == ErasedProof) "a family of propositions is an erased proof"
    assert (classify (Pi Explicit (name "n") (variable "Nat") (variable "Choice")) == ErasedProof) "a function into a proposition is an erased proof"
    assert (classify (Pi Explicit (name "c") (variable "Choice") (variable "Nat")) == Computational) "a function over a proof into data is computational"
    assert (classify (variable "Nat") == Computational) "data is computational"
    assert (classify (variable "Sig") == Computational) "data holding a proof is computational"
    assert (classify propositionSort == ErasedType) "the sort of propositions is an erased type"
    assert (classifyType scoped (variable "P") == ErasedProof) "a variable of the proposition sort is an erased proof"
    assert (classifyType dataScoped (variable "a") == Computational) "a variable of a data sort stays computational"
    assert (classify (Application Explicit (Application Explicit (Application Explicit Identity (variable "Nat")) (variable "Zero")) (variable "Zero")) == ErasedProof) "identity stays an erased proof"
    let table = either (const Map.empty) id (buildConstructorTable base)
        arity constructor = fmap conArity (Map.lookup (Identifier constructor) table)
    assert (arity "MkSig" == Just 1) "a proof field takes no storage in a pair"
    assert (arity "MkPack" == Just 1) "proof fields around data take no storage"
    assert (arity "MkHeld" == Just 1) "the data field of a held proof keeps its storage"
    assert (arity "Succ" == Just 1) "data fields keep their storage"

-- | what the compiler emits for programs that carry proofs.
testCompiledBodies :: Context -> IO ()
testCompiledBodies base = do
    context <-
        defineOrDie
            base
            ( Text.unlines
                [ "sigCall :: Nat"
                , "sigCall = sigNat (MkSig (Succ Zero) LeftChoice)"
                , ""
                , "packCall :: Nat"
                , "packCall = packMiddle (MkPack LeftChoice (Succ (Succ Zero)) RightChoice)"
                , ""
                , "heldCall :: Bool"
                , "heldCall = heldBool (MkHeld LeftChoice True)"
                , ""
                , "okCall :: Bool"
                , "okCall = argSpin (spin LeftChoice) Zero"
                , ""
                , "onlyCall :: Nat"
                , "onlyCall = useOnly MkOnly"
                , ""
                , "bothCall :: Nat"
                , "bothCall = useBoth (MkBoth LeftChoice MkOnly)"
                , ""
                , "anyCall :: Nat"
                , "anyCall = useAny RightChoice"
                ]
            )
    let select names = eraseSelectedDefinitions context (map Identifier names)
        reachable target = [unIdentifier name | name <- reachableDefinitions context [Identifier target]]
        linted names = case select names of
            Right lmodule | lintModule lmodule == Right () -> Just lmodule
            _ -> Nothing
        valueOf lmodule constructor arguments = case Map.lookup (Identifier constructor) (lmoduleConstructors lmodule) of
            Just tag -> LValCon tag arguments
            Nothing -> LValErased
        evaluates names target expected = case linted names of
            Just lmodule -> evalModule lmodule (Identifier target) == Right (expected lmodule)
            Nothing -> False
        zero lmodule = valueOf lmodule "Zero" []
        suc inner lmodule = valueOf lmodule "Succ" [inner lmodule]
        bool flag lmodule = valueOf lmodule (if flag then "True" else "False") []
    assert (evaluates (reachable "sigCall") "sigCall" (suc zero)) "a pair that holds a proof computes its data"
    assert (evaluates (reachable "packCall") "packCall" (suc (suc zero))) "data between two proofs computes"
    assert (evaluates (reachable "heldCall") "heldCall" (bool True)) "data after a proof computes"
    assert (evaluates (reachable "onlyCall") "onlyCall" zero) "a case on the one constructor of a proposition computes"
    assert (evaluates (reachable "bothCall") "bothCall" (suc zero)) "a case on a proposition with proof fields computes"
    assert (evaluates (reachable "anyCall") "anyCall" zero) "a variable pattern on a proof computes"
    assert
        ( "spin" `notElem` reachable "okCall"
            && case linted (reachable "okCall") of
                Just lmodule -> evalModule lmodule (Identifier "okCall") == Right (bool True lmodule)
                Nothing -> False
        )
        "a looping proof argument is not compiled or run"
    assert
        ( case select ["theProof"] of
            Right lmodule -> Map.notMember (Identifier "theProof") (lmoduleDeclarations lmodule)
            Left _ -> False
        )
        "a definition of a proposition has no runtime body"
    assert
        ( case select ["spin"] of
            Right lmodule -> Map.null (lmoduleDeclarations lmodule)
            Left _ -> False
        )
        "a function into a proposition has no runtime body"
    assert
        ( case select ["holdsNat"] of
            Left errors -> any isUnsupportedPattern errors
            Right _ -> False
        )
        "data cannot be read out of a proof at run time"
    assert (declarationCount (select (reachable "sigCall")) == Just 2) "only the pair function and its caller are compiled"
  where
    isUnsupportedPattern failure = case failure of
        UnsupportedErasurePattern _ -> True
        _ -> False
    declarationCount result = case result of
        Right lmodule -> Just (Map.size (lmoduleDeclarations lmodule))
        Left _ -> Nothing
