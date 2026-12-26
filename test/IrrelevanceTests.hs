{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-25
module IrrelevanceTests (testIrrelevance, sharedTrees) where

import AST (CaseBranch (..), Expression (..), Guard (..), GuardedRhs (..), Identifier (..), Pattern (..), Visibility (..))
import Core.Gate (verifyCoreContext)
import Data.Either (isLeft, isRight)
import Data.Maybe (isNothing)
import Data.Text (Text)
import qualified Data.Text as Text
import Parser (parseProgram)
import Support (assert, orFail)
import TypeChecker (Context, checkStatements, renderTypeDiagnostic)
import TypeChecker.CaseCongruence (AlignedBranch (..), alignBranches)
import TypeChecker.Types (extendContextType, runElab)
import TypeChecker.Unify (unify)

-- | the declarations every probe below builds on: a two constructor proposition,
-- families over it, a data family, a record with a proof field and a second proposition.
preamble :: Text
preamble =
    Text.unlines
        [ "data Choice :: Prop where"
        , "    LeftChoice :: Choice"
        , "    RightChoice :: Choice"
        , ""
        , "data Other :: Prop where"
        , "    OnlyOther :: Other"
        , ""
        , "data Wrap :: Choice -> Type where"
        , "    MkWrap :: Wrap LeftChoice"
        , ""
        , "data Idx :: Nat -> Type where"
        , "    MkIdx :: Idx Zero"
        , ""
        , "data Sig :: Type where"
        , "    MkSig :: Nat -> Choice -> Sig"
        , ""
        , "data Tag :: Prop -> Type where"
        , "    MkTag :: Tag Choice"
        , ""
        , "data Fam :: Choice -> Type where"
        , "    FamLeft :: Fam LeftChoice"
        , "    FamRight :: Fam RightChoice"
        , ""
        , "data Nest :: Prop where"
        , "    Base :: Nest"
        , "    Wrapped :: Nest -> Nest"
        , ""
        , "data Twice :: Nest -> Nest -> Type where"
        , "    MkTwice :: (n :: Nest) -> Twice n (Wrapped n)"
        , ""
        ]

-- | programs that must check in the elaborator and in the core.
acceptedProbes :: [(String, Text)]
acceptedProbes =
    [ ("a member of a family over one proof checks at another proof", "moved :: Wrap RightChoice\nmoved = MkWrap\n")
    , ("a branch for a member over the other proof", "pick :: Wrap RightChoice -> Nat\npick w = case w of\n    MkWrap -> Zero\n")
    , ("a clause for a member over the other proof", "pickClause :: Wrap RightChoice -> Nat\npickClause MkWrap = Zero\n")
    , ("a function between families over two proofs", "retag :: Wrap LeftChoice -> Wrap RightChoice\nretag w = w\n")
    , ("two stuck proofs index the same family", "relabel :: (a :: Choice) -> (b :: Choice) -> Wrap a -> Wrap b\nrelabel a b w = w\n")
    , ("a record with a proof field ignores the proof it holds", "sameSig :: Id Sig (MkSig Zero LeftChoice) (MkSig Zero RightChoice)\nsameSig = Refl\n")
    , ("evidence from a run for one proof serves the other", byRunPrelude <> "okLeft :: Id Bool (keep LeftChoice Zero) True\nokLeft = byRun (keep LeftChoice Zero)\n\nokRight :: Id Bool (keep RightChoice Zero) True\nokRight = okLeft\n")
    , ("an applied function ignores which proof it receives", "keep :: Choice -> Nat -> Nat\nkeep c n = n\n\nsameCall :: Id Nat (keep LeftChoice Zero) (keep RightChoice Zero)\nsameCall = Refl\n")
    , ("a function into a proposition is a proof", functionFamilies <> "movedFunction :: ProofFun (\\(n :: Nat) -> RightChoice)\nmovedFunction = MkProofFun\n")
    , ("a function from numbers to types ignores the proof it mentions", functionFamilies <> "movedTypes :: TypeFun (\\(n :: Nat) -> Wrap RightChoice)\nmovedTypes = MkTypeFun\n")
    , ("a stuck case in a type ignores the proof in a branch", stuckFamilies "k" "Nat" <> "moveStuck :: (n :: Nat) -> LeftFam n -> RightFam n\nmoveStuck n x = x\n")
    , ("large proofs are compared before their definitions are unfolded", sharedTrees "Prop" "Node Leaf Leaf" 14 <> "idw :: W p14 -> W q14\nidw w = w\n")
    ]

-- | two families of trees where every level uses the previous level twice, so
-- unfolding them is exponential in the depth. the declared sort says whether the
-- trees are proofs or data, the second argument is the bottom of the second family
-- (the first family bottoms out at a leaf), and the caller adds the use site.
sharedTrees :: Text -> Text -> Int -> Text
sharedTrees sort secondBottom depth =
    Text.unlines
        ([ "data Tree :: " <> sort <> " where"
         , "    Leaf :: Tree"
         , "    Node :: Tree -> Tree -> Tree"
         , ""
         , "data W :: Tree -> Type where"
         , "    MkW :: W Leaf"
         , ""
         , "p0 :: Tree"
         , "p0 = Leaf"
         , "q0 :: Tree"
         , "q0 = " <> secondBottom
         ]
            ++ concatMap level [1 .. depth])
  where
    level index = concatMap (side index) ["p", "q"]
    side index name =
        [ name <> Text.pack (show index) <> " :: Tree"
        , name <> Text.pack (show index) <> " = Node " <> name <> Text.pack (show (index - 1)) <> " " <> name <> Text.pack (show (index - 1))
        ]

-- | families of functions: one indexed by a proof valued function, one by a type valued
-- function and one by a number valued function.
functionFamilies :: Text
functionFamilies =
    Text.unlines
        [ "data ProofFun :: (Nat -> Choice) -> Type where"
        , "    MkProofFun :: ProofFun (\\(n :: Nat) -> LeftChoice)"
        , ""
        , "data TypeFun :: (Nat -> Type) -> Type where"
        , "    MkTypeFun :: TypeFun (\\(n :: Nat) -> Wrap LeftChoice)"
        , ""
        , "data DataFun :: (Nat -> Nat) -> Type where"
        , "    MkDataFun :: DataFun (\\(n :: Nat) -> Zero)"
        , ""
        ]

-- | two type families defined by a case on a number that differ only in the proof they
-- mention. the first argument names the variable the right family binds in its
-- successor branch, and the second is the type the right family returns there.
stuckFamilies :: Text -> Text -> Text
stuckFamilies variable successor =
    Text.unlines
        [ "LeftFam :: Nat -> Type"
        , "LeftFam n = case n of"
        , "    Zero -> Wrap LeftChoice"
        , "    Succ m -> Nat"
        , ""
        , "RightFam :: Nat -> Type"
        , "RightFam n = case n of"
        , "    Zero -> Wrap RightChoice"
        , "    Succ " <> variable <> " -> " <> successor
        , ""
        ]

-- | a function over a proof and a number, used to run code beside proof arguments.
byRunPrelude :: Text
byRunPrelude = "isZeroNat :: Nat -> Bool\nisZeroNat n = case n of\n    Zero -> True\n    Succ k -> False\n\nkeep :: Choice -> Nat -> Bool\nkeep c n = isZeroNat n\n\n"

-- | programs that must be rejected, each with text its diagnostic must contain.
rejectedProbes :: [(String, Text, Text)]
rejectedProbes =
    [ ("data in a type is not interchangeable", "bad :: Idx (Succ Zero)\nbad = MkIdx\n", "Type mismatch")
    , ("a record with different data is not interchangeable", "bad :: Id Sig (MkSig Zero LeftChoice) (MkSig (Succ Zero) LeftChoice)\nbad = Refl\n", "Type mismatch")
    , ("the proposition itself is not a proof of anything", "bad :: Tag Other\nbad = MkTag\n", "Type mismatch")
    , ("proofs of different propositions are not interchangeable", "bad :: Wrap OnlyOther\nbad = MkWrap\n", "Type mismatch")
    , ("evidence from a run does not cover different data", byRunPrelude <> "okLeft :: Id Bool (keep LeftChoice Zero) True\nokLeft = byRun (keep LeftChoice Zero)\n\nbad :: Id Bool (keep RightChoice (Succ Zero)) True\nbad = okLeft\n", "Type mismatch")
    , ("a run that returns false stays rejected beside a proof argument", byRunPrelude <> "bad :: Id Bool (keep LeftChoice (Succ Zero)) True\nbad = byRun (keep LeftChoice (Succ Zero))\n", "did not evaluate to True")
    , ("two family members stay distinct", "bad :: Id (Fam RightChoice) FamLeft FamRight\nbad = Refl\n", "Type mismatch")
    , ("functions into data stay apart", functionFamilies <> "bad :: DataFun (\\(n :: Nat) -> Succ Zero)\nbad = MkDataFun\n", "Type mismatch")
    , ("functions into different types stay apart", functionFamilies <> "bad :: TypeFun (\\(n :: Nat) -> Nat)\nbad = MkTypeFun\n", "Type mismatch")
    , ("a stuck case in a type keeps different data in a branch apart", stuckFamilies "k" "Bool" <> "bad :: (n :: Nat) -> LeftFam n -> RightFam n\nbad n x = x\n", "Type mismatch")
    , ("trees of data stay apart however they are shared", sharedTrees "Type" "Node Leaf Leaf" 3 <> "bad :: W p3 -> W q3\nbad w = w\n", "Type mismatch")
    ]

-- | attempts to derive an empty type from interchangeable proofs, each rejected by the
-- elaborator with the text its diagnostic must contain.
attackProbes :: [(String, Text, Text)]
attackProbes =
    [ ("an empty match on a family that proofs now inhabit", "onlyLeft :: Wrap RightChoice -> Void\nonlyLeft w = case w of {}\n", "Non-exhaustive")
    , ("an empty match returning an impossible identity", "onlyLeft :: Wrap RightChoice -> Id Bool True False\nonlyLeft w = case w of {}\n", "Non-exhaustive")
    , ("a two member family missing the member over the other proof", "gone :: Fam RightChoice -> Nat\ngone f = case f of\n    FamRight -> Zero\n", "Non-exhaustive")
    , ("an index that contains itself under a proof constructor", "noTwice :: (m :: Nest) -> Twice m m -> Void\nnoTwice m t = case t of {}\n", "Non-exhaustive")
    , ("data that contains itself inside a proof", boxes <> "noLoop :: (b :: Box) -> Id Box b (Keep (MkHeld Box b)) -> Void\nnoLoop b h = case h of {}\n", "Non-exhaustive")
    , ("an index that contains itself inside a proof", boxes <> "noLoop :: (b :: Box) -> SameBox b (Keep (MkHeld Box b)) -> Void\nnoLoop b h = case h of {}\n", "Non-exhaustive")
    , ("data that contains itself inside a proof of an identity", boxes <> "noLoop :: (b :: Box) -> Id Box b (Store (MkStated (Id Box b b) (Refl Box b))) -> Void\nnoLoop b h = case h of {}\n", "Non-exhaustive")
    ]

{- | empty matches on data that contains itself outside every proof, which stay impossible.
the core has no form for a match on an identity between constructors, so only the elaborator reads them.
-}
cycleProbes :: [(String, Text)]
cycleProbes =
    [ ("a number that is its own successor", "noLoop :: (n :: Nat) -> Id Nat n (Succ n) -> Void\nnoLoop n h = case h of {}\n")
    , ("data that contains itself beside a proof", boxes <> "noLoop :: (b :: Box) -> Id Box b (Beside b (MkHeld Nat Zero)) -> Void\nnoLoop b h = case h of {}\n")
    ]

-- | data with a field for a proof of any proposition, and a proposition that any value proves.
boxes :: Text
boxes =
    Text.unlines
        [ "data Held :: Prop where"
        , "    MkHeld :: (a :: Type) -> a -> Held"
        , ""
        , "data Stated :: Type where"
        , "    MkStated :: (p :: Prop) -> p -> Stated"
        , ""
        , "data Box = Closed | Keep Held | Store Stated | Beside Box Held"
        , ""
        , "data SameBox :: Box -> Box -> Type where"
        , "    MkSameBox :: (b :: Box) -> SameBox b b"
        , ""
        ]

-- | run every probe against a context that already has the prelude.
testIrrelevance :: Context -> IO ()
testIrrelevance preludeContext = do
    base <- checkText "irrelevance preamble" preludeContext preamble
    mapM_ (assertAccepted base) acceptedProbes
    mapM_ (assertRejected base) rejectedProbes
    mapM_ (assertAttackRejected base) attackProbes
    mapM_ (\(label, source) -> checkText label base source) cycleProbes
    testUnifier base
    testPatternBinders base
    testBranchAlignment

-- | parse and check source text in a context, stopping the suite on any failure.
checkText :: String -> Context -> Text -> IO Context
checkText label context source = do
    statements <- orFail (label ++ " parse") (parseProgram source)
    (updated, _, _) <- orFail label (checkStatements context statements)
    pure updated

-- | assert that the elaborator accepts a program and the core agrees on the whole context.
assertAccepted :: Context -> (String, Text) -> IO ()
assertAccepted base (label, source) = do
    updated <- checkText label base source
    assert (verifyCoreContext updated == Right ()) (label ++ ": the core rejected an accepted program")

-- | assert that the elaborator rejects a program with the expected diagnostic text.
assertRejected :: Context -> (String, Text, Text) -> IO ()
assertRejected base (label, source, expected) = do
    statements <- orFail (label ++ " parse") (parseProgram source)
    case checkStatements base statements of
        Left diagnostic ->
            assert
                (expected `Text.isInfixOf` renderTypeDiagnostic Nothing Nothing diagnostic)
                (label ++ ": diagnostic does not mention " ++ Text.unpack expected ++ ": " ++ show diagnostic)
        Right _ -> assert False (label ++ ": the elaborator accepted the program")

-- | assert that the elaborator itself rejects an attack, without relying on the core.
assertAttackRejected :: Context -> (String, Text, Text) -> IO ()
assertAttackRejected base (label, source, expected) = do
    statements <- orFail (label ++ " parse") (parseProgram source)
    case checkStatements base statements of
        Left diagnostic ->
            assert
                (expected `Text.isInfixOf` renderTypeDiagnostic Nothing Nothing diagnostic)
                (label ++ ": diagnostic does not mention " ++ Text.unpack expected ++ ": " ++ show diagnostic)
        Right _ -> assert False (label ++ ": the elaborator accepted the attack")

-- | the unifier on bare terms: proofs of one proposition unify, and nothing else does.
testUnifier :: Context -> IO ()
testUnifier base = do
    let name = Variable . Identifier
        unifies left right = isRight (runElab base (unify base left right))
    assert (unifies (name "LeftChoice") (name "RightChoice")) "two proofs of one proposition unify"
    assert (not (unifies (name "LeftChoice") (name "OnlyOther"))) "proofs of different propositions do not unify"
    assert (not (unifies (name "Choice") (name "Other"))) "two propositions do not unify"
    assert (not (unifies (name "Zero") (Application Explicit (name "Succ") (name "Zero")))) "different numbers do not unify"
    assert (isLeft (runElab base (unify base (name "Zero") (name "LeftChoice")))) "a number and a proof do not unify"

-- | variables bound by a case pattern are never read as proofs, even when the fresh
-- name chosen for one of them collides with a proof that is in scope.
testPatternBinders :: Context -> IO ()
testPatternBinders base = do
    let name = Variable . Identifier
        scoped = extendContextType (Identifier "s") (name "Nat") (extendContextType (Identifier "c1") (name "Choice") base)
        branch body = CaseBranch (PatCon (Identifier "Succ") [PatVar (Identifier "c")]) [GuardedRhs [] body] []
        caseOf body = Case (name "s") Nothing [branch body]
        caseWith body = Case (name "s") Nothing [CaseBranch (PatCon (Identifier "Succ") [PatWild]) [GuardedRhs [] body] []]
        unifies left right = isRight (runElab scoped (unify scoped left right))
    assert (unifies (caseOf (name "c")) (caseOf (name "c"))) "two equal cases unify"
    assert (not (unifies (caseOf (name "c")) (caseOf (name "RightChoice")))) "a pattern variable is not a proof"
    assert (not (unifies (caseOf (name "RightChoice")) (caseOf (name "c")))) "a pattern variable is not a proof on the right either"
    assert (unifies (caseWith (name "LeftChoice")) (caseWith (name "RightChoice"))) "closed proofs in the branches of two cases are interchangeable"
    assert (not (unifies (caseWith (name "Zero")) (caseWith (name "True")))) "closed data in the branches of two cases stays apart"

-- | the branches of two cases pair up only when their shapes agree, and bound names are shared.
testBranchAlignment :: IO ()
testBranchAlignment = do
    let name = Variable . Identifier
        branch variable body = CaseBranch (PatCon (Identifier "Succ") [PatVar (Identifier variable)]) [GuardedRhs [] body] []
        guarded = CaseBranch (PatCon (Identifier "Succ") [PatVar (Identifier "m")]) [GuardedRhs [BoolGuard (name "ok")] (name "m")] []
        plain = branch "m" (name "m")
    case alignBranches [branch "m" (name "m")] [branch "k" (name "k")] of
        Just [aligned] -> do
            assert (alignedLeft aligned == alignedRight aligned) "branches that differ only in a bound name become equal"
            assert (length (alignedBinders aligned) == 1) "one bound name gives one binder"
        other -> assert False ("the branches did not align: " ++ show other)
    assert (isNothing (alignBranches [plain] [])) "branch lists of different length do not align"
    assert (isNothing (alignBranches [plain] [guarded])) "a guarded branch does not align"
    assert (isNothing (alignBranches [plain] [CaseBranch PatWild [GuardedRhs [] (name "m")] []])) "branches with different patterns do not align"
