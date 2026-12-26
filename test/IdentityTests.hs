{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-26
module IdentityTests (testIdentity) where

import AST (CaseBranch (..), Expression (..), GuardedRhs (..), Identifier (..), Literal (..), Pattern (..))
import Compiler.LIR (LAlt (..), LDecl (..), LExpr (..), LModule (..))
import Compiler.LIR.Erase (eraseSelectedDefinitions)
import Compiler.LIR.Eval (LValue (..), evalExpression)
import Compiler.LIR.Lint (lintModule)
import Control.Exception (evaluate)
import Core.Gate (verifyCoreContext)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import Evaluation.Strict (StrictValue (..), evalStrictClosedErased)
import qualified Module
import Parser (parseProgram)
import Support (assert, orFail)
import System.Timeout (timeout)
import TypeChecker (Context, checkStatements, renderTypeDiagnostic)
import TypeChecker.ProofErasure (strictErasure)

{- | the declarations the probes build on: two propositions with several proofs, a number
helper, partial functions that loop and a lift of a proposition into a type.
-}
preamble :: Text
preamble =
    Text.unlines
        [ "data Choice :: Prop where"
        , "    LeftChoice :: Choice"
        , "    RightChoice :: Choice"
        , ""
        , "data Lift (p :: Prop) = Lift p"
        , ""
        , "data Wrap (p :: Prop) = MkWrap p"
        , ""
        , "data Fields :: Prop where"
        , "    MkFields :: Nat -> Fields"
        , ""
        , "data Idx :: Choice -> Type where"
        , "    IdxLeft :: Idx LeftChoice"
        , ""
        , "data Numbered :: Nat -> Prop where"
        , "    NumberedZero :: Numbered Zero"
        , ""
        , "data Sized :: Nat -> Type where"
        , "    SizedZero :: Sized Zero"
        , ""
        , "isZeroNat :: Nat -> Bool"
        , "isZeroNat n = case n of"
        , "    Zero -> True"
        , "    Succ k -> False"
        , ""
        , "partial spinId :: Id Nat Zero Zero -> Id Nat Zero Zero"
        , "spinId p = spinId p"
        , ""
        , "useId :: Id Nat Zero Zero -> Nat -> Bool"
        , "useId p n = isZeroNat n"
        , ""
        , "ignoreProof :: {p :: Prop} -> p -> Nat"
        , "ignoreProof _ = Zero"
        , ""
        ]

-- | programs that must check in the elaborator and in the core.
acceptedProbes :: [(String, Text)]
acceptedProbes =
    [ ("an identity type is a proposition", "idIsProp :: Nat -> Prop\nidIsProp n = Id Nat n n\n")
    , ("two proofs of one identity are equal", "uip :: {a :: Type} -> {x y :: a} -> (p q :: Id a x y) -> Id (Id a x y) p q\nuip p q = Refl (Id a x y) p\n")
    , ("a proof of an identity is the reflexivity proof", "uipRefl :: (p :: Id Nat Zero Zero) -> Id (Id Nat Zero Zero) p (Refl Nat Zero)\nuipRefl p = Refl (Id Nat Zero Zero) p\n")
    , ("an identity over a type universe", "overType :: Id Type Nat Nat\noverType = Refl Type Nat\n\noverTypeOfTypes :: Id (Type 1) Type Type\noverTypeOfTypes = Refl (Type 1) Type\n")
    , ("an identity over a proposition", "overProposition :: {P :: Prop} -> (p q :: P) -> Id P p q\noverProposition p q = Refl P p\n")
    , ("the eliminator returns a type", "intoType :: Id Nat Zero Zero -> Type\nintoType p = J Nat Zero (\\y _ -> Type) Nat Zero p\n")
    , ("the eliminator returns a type of types", "intoTypes :: Id Nat Zero Zero -> Type 1\nintoTypes p = J Nat Zero (\\y _ -> Type 1) Type Zero p\n")
    , ("the eliminator moves a value along an identity between types", "castAlong :: Id Type Nat Bool -> Nat -> Bool\ncastAlong h n = J Type Nat (\\t _ -> t) n Bool h\n")
    , ("the eliminator moves a proof", "moveProof :: Id Nat Zero Zero -> Id Nat Zero Zero\nmoveProof p = J Nat Zero (\\y _ -> Id Nat Zero y) (Refl Nat Zero) Zero p\n")
    , ("the empty eliminator returns a proof", "fromVoid :: Void -> Id Nat Zero (Succ Zero)\nfromVoid v = abort (Id Nat Zero (Succ Zero)) v\n")
    , ("the eliminator reduces on a proof between equal ends", "kEliminator :: (n :: Nat) -> (h :: Id Nat n n) -> Id Nat (J Nat n (\\y _ -> Nat) (Succ Zero) n h) (Succ Zero)\nkEliminator n h = Refl Nat (Succ Zero)\n")
    , ("a match reduces on a proof between equal ends", "kMatch :: (n :: Nat) -> (h :: Id Nat n n) -> Id Nat (case h of { Refl -> Succ Zero }) (Succ Zero)\nkMatch n h = Refl Nat (Succ Zero)\n")
    , ("a match on a proof between ends that agree after reduction", "kReduced :: (n :: Nat) -> (h :: Id Nat (addition n Zero) (addition n Zero)) -> Id Nat (case h of { Refl -> Zero }) Zero\nkReduced n h = Refl Nat Zero\n")
    , ("two proofs under the eliminator give equal results", "sameTransport :: {n m :: Nat} -> (p q :: Id Nat n m) -> (f :: Nat -> Type) -> (x :: f n) -> Id (f m) (transport f p x) (transport f q x)\nsameTransport p q f x = Refl (f m) (transport f p x)\n")
    , ("a function over proofs accepts an identity", "useProof :: Nat\nuseProof = ignoreProof (Refl Nat Zero)\n")
    , ("an identity inside a container goes through a lift", "boxed :: Maybe (Lift (Id Nat Zero Zero))\nboxed = Just (Lift (Refl Nat Zero))\n")
    , ("a hole for the type of a reflexivity proof", "holeRefl :: Id Nat Zero Zero\nholeRefl = Refl _ Zero\n\nholeVariable :: (n :: Nat) -> Id Nat n n\nholeVariable n = Refl _ n\n")
    , ("a hole for the type of the eliminator", "holeEliminator :: (x y :: Nat) -> Id Nat x y -> Id Nat y x\nholeEliminator x y p = J _ x (\\z _ -> Id Nat z x) (Refl _ x) y p\n")
    , ("a hole for the type of the empty eliminator", "holeNumber :: Void -> Nat\nholeNumber v = abort _ v\n\nholeProof :: Void -> Id Nat Zero (Succ Zero)\nholeProof v = abort _ v\n")
    , ("a run ignores a looping identity proof", "okSpin :: Id Bool (useId (spinId (Refl Nat Zero)) Zero) True\nokSpin = byRun (useId (spinId (Refl Nat Zero)) Zero)\n")
    ]

-- | programs that only the elaborator is asked about, because the core has no form for them.
elaboratorOnlyProbes :: [(String, Text)]
elaboratorOnlyProbes =
    [ ("a match on an identity between constructors of data is empty", "noConfusion :: Id Bool True False -> Void\nnoConfusion p = case p of {}\n")
    , ("a clause pattern that repeats a parameter name shadows it as a case does", "shadowCase :: Nat -> Nat -> Id Nat (Succ Zero) (Succ Zero) -> Nat\nshadowCase a b h = case h of { Refl _ a -> a }\n\nshadowClause :: Nat -> Nat -> Id Nat (Succ Zero) (Succ Zero) -> Nat\nshadowClause a b (Refl _ a) = a\n\ncaseValue :: Id Nat (shadowCase (Succ (Succ Zero)) Zero (Refl Nat (Succ Zero))) (Succ Zero)\ncaseValue = Refl Nat (Succ Zero)\n\nclauseValue :: Id Nat (shadowClause (Succ (Succ Zero)) Zero (Refl Nat (Succ Zero))) (Succ Zero)\nclauseValue = Refl Nat (Succ Zero)\n")
    , ("a case pattern that repeats a name binds the last occurrence", "lastBinding :: Nat -> Nat -> Nat\nlastBinding a b = case Pair a b of { Pair x x -> x }\n\nlastValue :: Id Nat (lastBinding Zero (Succ Zero)) (Succ Zero)\nlastValue = Refl Nat (Succ Zero)\n")
    , ("a match on equal wrapped proofs of one proposition", "wrappedEnds :: Id (Wrap Choice) (MkWrap LeftChoice) (MkWrap RightChoice) -> Nat\nwrappedEnds h = case h of { Refl -> Zero }\n")
    , ("a match on wrapped proofs whose fields differ", "wrappedFields :: Id (Wrap Fields) (MkWrap (MkFields Zero)) (MkWrap (MkFields (Succ Zero))) -> Nat\nwrappedFields h = case h of { Refl -> Zero }\n")
    , ("a match on a family indexed by a proof of another proof", "useIndex :: Idx RightChoice -> Nat\nuseIndex IdxLeft = Zero\n")
    , ("a case on a family indexed by a proof of another proof", "caseIndex :: Idx RightChoice -> Nat\ncaseIndex i = case i of { IdxLeft -> Zero }\n")
    , ("a reflexivity pattern that names the type and the end", "readEnd :: Id Int 7 7 -> Int\nreadEnd p = case p of { Refl _ v -> v }\n")
    , ("a run reads the end from the type of an identity proof", "reflEnd :: {x y :: Int} -> Id Int x y -> Int\nreflEnd prf = case prf of { Refl _ v -> v }\n\nokEnd :: Id Bool (reflEnd (Refl Int 42) == 42) True\nokEnd = byRun (reflEnd (Refl Int 42) == 42)\n")
    ]

-- | programs that must be refused, with text the diagnostic must contain.
rejectedProbes :: [(String, Text, Text)]
rejectedProbes =
    [ ("an identity type is not a type", "notType :: Nat -> Type\nnotType n = Id Nat n n\n", "Expected: Type  |  Actual: Prop")
    , ("an identity type cannot be stored in a container", "stored :: Maybe (Id Nat Zero Zero)\nstored = Nothing\n", "Expected: Type  |  Actual: Prop")
    , ("reflexivity does not prove distinct numbers equal", "unequal :: Id Nat Zero (Succ Zero)\nunequal = Refl Nat Zero\n", "Type mismatch")
    , ("a cast along an assumed identity between types does not compute", "stuckCast :: (h :: Id Type Nat Bool) -> (n :: Nat) -> Id Bool (J Type Nat (\\t _ -> t) n Bool h) True\nstuckCast h n = Refl Bool True\n", "Type mismatch")
    , ("a cast along an assumed identity keeps the target type", "wrongCast :: (h :: Id Type Nat Bool) -> (n :: Nat) -> Nat\nwrongCast h n = J Type Nat (\\t _ -> t) n Bool h\n", "Type mismatch")
    , ("the eliminator stays stuck on a proof between different variables", "stuckEliminator :: (n m :: Nat) -> (h :: Id Nat n m) -> Id Nat (J Nat n (\\y _ -> Nat) Zero m h) Zero\nstuckEliminator n m h = Refl Nat Zero\n", "Type mismatch")
    , ("a match stays stuck on a proof between different variables", "stuckMatch :: (n m :: Nat) -> (h :: Id Nat n m) -> Id Nat (case h of { Refl -> Zero }) Zero\nstuckMatch n m h = Refl Nat Zero\n", "Type mismatch")
    , ("an identity between proofs is not an empty match", "noProof :: Id Choice LeftChoice RightChoice -> Void\nnoProof p = case p of {}\n", "Non-exhaustive")
    , ("an identity between propositions is not an empty match", "noPropEq :: Id Prop (Id Nat Zero Zero) (Id Nat Zero (Succ Zero)) -> Void\nnoPropEq h = case h of {}\n", "Non-exhaustive")
    , ("an identity between indexed propositions is not an empty match", "noNumbered :: Id Prop (Numbered Zero) (Numbered (Succ Zero)) -> Void\nnoNumbered h = case h of {}\n", "Non-exhaustive")
    , ("an identity between indexed types is not an empty match", "noSized :: Id Type (Sized Zero) (Sized (Succ Zero)) -> Void\nnoSized h = case h of {}\n", "Non-exhaustive")
    , ("an identity between types of one family is not an empty match", "noPrimitive :: Id Type Int Float -> Void\nnoPrimitive h = case h of {}\n", "Non-exhaustive")
    , ("an identity between wrapped proofs with different fields is not an empty match", "noFields :: Id (Wrap Fields) (MkWrap (MkFields Zero)) (MkWrap (MkFields (Succ Zero))) -> Void\nnoFields h = case h of {}\n", "Non-exhaustive")
    , ("an identity between two numbers needs a proof of equal numbers", "badUniqueness :: (p :: Id Nat Zero Zero) -> Id (Id Nat Zero Zero) p (Refl Nat (Succ Zero))\nbadUniqueness p = Refl (Id Nat Zero Zero) p\n", "Type mismatch")
    ]

{- | written reflexivity fields must remain subject to equality of the identity's ends.
module loading distinguishes an elaborator refusal from a core-only refusal.
-}
testWrittenReflexivityPatterns :: IO ()
testWrittenReflexivityPatterns = do
    failures <- concat <$> mapM writtenRefusalFailures probes
    assert (null failures) (unlines failures)
  where
    probes =
        [ ("wild reflexivity fields", "test/fixtures/reflexivity/WrittenReflWild.amb")
        , ("named reflexivity fields used in a branch", "test/fixtures/reflexivity/WrittenReflNamed.amb")
        ]

{- | equal-end written reflexivity patterns remain usable by modules and compiled code.
the fixture also records byRun facts for the no-field and both-field spellings.
-}
testWrittenReflexivityControls :: IO ()
testWrittenReflexivityControls = do
    result <- Module.loadModule "test/fixtures/reflexivity/WrittenReflControls.amb"
    case result of
        Left errorValue -> assert False ("written reflexivity controls failed to load: " ++ show errorValue)
        Right context -> do
            lmodule <- orFail "written reflexivity controls erase" (eraseSelectedDefinitions context (map Identifier ["identityAt", "bareField", "wildFields", "namedFields"]))
            assert (lintModule lmodule == Right ()) ("written reflexivity controls lint: " ++ show (lintModule lmodule))
            let call name = evalExpression lmodule (LApp (LGlobal (Identifier name)) LUnitErased)
                expected = Right (LValLit (LitInt 7))
            mapM_ (\name -> assert (call name == expected) (Text.unpack name ++ " computes through compiled code")) ["bareField", "wildFields", "namedFields"]

{- | reports a probe unless its module is refused by the elaborator.
the core gate has a distinct error constructor and cannot satisfy this check.
-}
writtenRefusalFailures :: (String, FilePath) -> IO [String]
writtenRefusalFailures (label, path) = do
    result <- Module.loadModule path
    pure $ case result of
        Left (Module.ModuleTypeError errorPath diagnostic)
            | Text.pack path `Text.isSuffixOf` Text.pack errorPath
            , "type mismatch" `Text.isInfixOf` Text.toLower (renderTypeDiagnostic Nothing Nothing diagnostic) ->
                []
            | otherwise -> [label ++ ": wrong elaborator error: " ++ show errorPath ++ ": " ++ Text.unpack (renderTypeDiagnostic Nothing Nothing diagnostic)]
        Left (Module.ModuleCoreValidationError _ message) -> [label ++ ": refused only by the core: " ++ Text.unpack message]
        Left errorValue -> [label ++ ": failed for an unrelated reason: " ++ show errorValue]
        Right _ -> [label ++ ": the elaborator accepted the program"]

-- | run every probe against a context that already has the prelude.
testIdentity :: Context -> IO ()
testIdentity preludeContext = do
    base <- checkText "identity preamble" preludeContext preamble
    mapM_ (assertAccepted base) acceptedProbes
    mapM_ (assertElaborated base) elaboratorOnlyProbes
    mapM_ (assertRejected base) rejectedProbes
    testWrittenReflexivityPatterns
    testWrittenReflexivityControls
    testConversionCost base
    testStrictMatches base
    testCompiledMatches base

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

-- | assert that the elaborator accepts a program.
assertElaborated :: Context -> (String, Text) -> IO ()
assertElaborated base (label, source) = do
    _ <- checkText label base source
    pure ()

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

-- | the strict evaluator matches an identity proof by its pattern and reads nothing from it.
testStrictMatches :: Context -> IO ()
testStrictMatches base = do
    let name = Identifier
        variable = Variable . name
        branch pattern body = CaseBranch pattern [GuardedRhs [] body] []
        caseOn scrutinee branches = Case scrutinee Nothing branches
        constructors = Set.fromList (map name ["LeftChoice", "True"])
        evaluates expression = fmap fst (evalStrictClosedErased (strictErasure base) 50 Map.empty constructors expression)
        trueValue = SValCon (name "True") []
        proof = variable "LeftChoice"
        reflexivity = PatCon (name "Refl")
        isFailure = either (const True) (const False)
    assert (evaluates (caseOn proof [branch (reflexivity []) (variable "True")]) == Right trueValue) "a bare reflexivity pattern matches a proof"
    assert (evaluates (caseOn proof [branch (reflexivity [PatWild, PatWild]) (variable "True")]) == Right trueValue) "a reflexivity pattern with wildcards matches a proof"
    assert (evaluates (caseOn proof [branch (reflexivity [PatVar (name "t"), PatVar (name "e")]) (variable "True")]) == Right trueValue) "names the branch never reads match a proof"
    assert (isFailure (evaluates (caseOn proof [branch (reflexivity [PatWild, PatVar (name "e")]) (variable "e")]))) "the end of an identity proof is never read"
    assert (isFailure (evaluates (caseOn proof [branch (reflexivity [PatWild, PatCon (name "True") []]) (variable "True")]))) "a constructor never matches the end of an identity proof"
    assert (isFailure (evaluates (caseOn proof [branch (reflexivity [PatWild]) (variable "True")]))) "a reflexivity pattern with the wrong arity never matches"

-- | the compiler gives an identity proof no storage and still runs the branch a match on it selects.
testCompiledMatches :: Context -> IO ()
testCompiledMatches base = do
    context <-
        checkText "compiled identity probes" base $
            Text.unlines
                [ "agreeing :: Id Nat Zero Zero -> Nat -> Nat"
                , "agreeing p n = case p of { Refl -> n }"
                , ""
                , "differing :: {x y :: Nat} -> Id Nat x y -> Nat -> Nat"
                , "differing p n = case p of { Refl -> n }"
                , ""
                , "endRead :: Id Int 7 7 -> Int"
                , "endRead p = case p of { Refl _ v -> v }"
                , ""
                , "partial spinNat :: Nat -> Nat"
                , "spinNat n = spinNat n"
                , ""
                , "deadEnd :: Id Nat (spinNat Zero) (spinNat Zero) -> Nat"
                , "deadEnd p = case p of { Refl _ v -> Zero }"
                , ""
                , "lazyEnd :: Id Nat (spinNat Zero) (spinNat Zero) -> Bool -> Nat"
                , "lazyEnd p flag = case p of { Refl _ v -> if flag then Zero else v }"
                ]
    case eraseSelectedDefinitions context (map Identifier ["agreeing", "differing", "endRead", "spinNat", "deadEnd", "lazyEnd"]) of
        Left errors -> assert False ("the identity probes failed to erase: " ++ show errors)
        Right lmodule -> do
            let call name arguments = evalExpression lmodule (foldl LApp (LGlobal (Identifier name)) arguments)
                five = LLit (LitInt 5)
            assert (lintModule lmodule == Right ()) ("the erased identity probes lint: " ++ show (lintModule lmodule))
            assert (call "agreeing" [LUnitErased, five] == Right (LValLit (LitInt 5))) "a match on a proof between equal ends runs its branch"
            assert (call "differing" [LUnitErased, LUnitErased, LUnitErased, five] == Right (LValLit (LitInt 5))) "a match on a proof between variables runs its branch"
            assert (call "endRead" [LUnitErased] == Right (LValLit (LitInt 7))) "the end named by a pattern comes from the type"
            let bodyOf name = maybe LUnreachable ldeclBody (Map.lookup (Identifier name) (lmoduleDeclarations lmodule))
            assert (not (bindsGlobal (Identifier "spinNat") (bodyOf "deadEnd"))) "an unused end of an identity proof is not bound by a strict let"
            assert (not (mentionsGlobal (Identifier "spinNat") (bodyOf "deadEnd"))) "an unused end of an identity proof is never computed"
            assert (not (bindsGlobal (Identifier "spinNat") (bodyOf "lazyEnd"))) "a used end of an identity proof is computed where it is used"
            assert (mentionsGlobal (Identifier "spinNat") (bodyOf "lazyEnd")) "a used end of an identity proof is still computed"

-- | the direct subexpressions of an erased expression.
subExpressions :: LExpr -> [LExpr]
subExpressions expression = case expression of
    LLam _ body -> [body]
    LApp function argument -> [function, argument]
    LCon _ arguments -> arguments
    LPrim _ arguments -> arguments
    LLet _ value body -> [value, body]
    LLetRec bindings body -> map snd bindings ++ [body]
    LCase scrutinee alternatives -> scrutinee : map alternativeBody alternatives
    _ -> []
  where
    alternativeBody alternative = case alternative of
        LAltCon _ _ body -> body
        LAltLit _ body -> body
        LAltDefault body -> body

-- | tells whether an erased expression refers to a global anywhere.
mentionsGlobal :: Identifier -> LExpr -> Bool
mentionsGlobal name expression = expression == LGlobal name || any (mentionsGlobal name) (subExpressions expression)

-- | tells whether an erased expression has a let whose value refers to a global, which a strict run computes on entry.
bindsGlobal :: Identifier -> LExpr -> Bool
bindsGlobal name expression = case expression of
    LLet _ value _ | mentionsGlobal name value -> True
    _ -> any (bindsGlobal name) (subExpressions expression)

-- | the doubling function whose value the conversion check must compare without unfolding it at every level.
doublingSource :: Int -> Text
doublingSource depth =
    Text.unlines
        [ "big :: Nat -> Nat"
        , "big Zero = Succ Zero"
        , "big (Succ n) = addition (big n) (big n)"
        , ""
        , "depth :: Nat"
        , "depth = " <> Text.replicate depth "Succ (" <> "Zero" <> Text.replicate depth ")"
        , ""
        , "agree :: Id Nat (big depth) (addition (big depth) Zero)"
        , "agree = Refl Nat (big depth)"
        ]

-- | a conversion between two unfoldings of a doubling function finishes in seconds, as it did before proofs were irrelevant.
testConversionCost :: Context -> IO ()
testConversionCost base = do
    statements <- orFail "conversion cost parse" (parseProgram (doublingSource 5))
    outcome <- timeout 20000000 (evaluate (either (const False) (const True) (checkStatements base statements)))
    assert (outcome == Just True) "comparing two unfoldings of a doubling function finishes within twenty seconds"
