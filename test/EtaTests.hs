{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-23
module EtaTests (testEta) where

import Core.Gate (verifyCoreContext)
import Data.Text (Text)
import qualified Data.Text as Text
import Parser (parseProgram)
import Support (assert, orFail)
import TypeChecker (Context, checkStatements, renderTypeDiagnostic)

-- | the declarations the probes build on: a recursive function, a constructor, a data type
-- indexed by a function and the relation that makes two functions equal on every argument.
preamble :: Text
preamble =
    Text.unlines
        [ "double :: Nat -> Nat"
        , "double Zero = Zero"
        , "double (Succ n) = Succ (Succ (double n))"
        , ""
        , "pickFunction :: Nat -> Nat -> Nat"
        , "pickFunction Zero = double"
        , "pickFunction (Succ k) = Succ"
        , ""
        , "data Indexed :: (Nat -> Nat) -> Type where"
        , "    MkIndexed :: (f :: Nat -> Nat) -> Indexed f"
        , ""
        , "useIndexed :: (g :: Nat -> Nat) -> Indexed g -> Nat"
        , "useIndexed g t = Zero"
        , ""
        , "data Choice :: Prop where"
        , "    LeftChoice :: Choice"
        , "    RightChoice :: Choice"
        , ""
        , "FunctionRelation :: (Nat -> Nat) -> (Nat -> Nat) -> Prop"
        , "FunctionRelation f g = (x :: Nat) -> Id Nat (f x) (g x)"
        , ""
        , "applyClass :: Quot (Nat -> Nat) FunctionRelation -> Nat -> Nat"
        , "applyClass q x = Quot.lift (Nat -> Nat) FunctionRelation Nat (\\h -> h x) (\\a b p -> p x) q"
        , ""
        , "Related :: Nat -> Nat -> Prop"
        , "Related a b = Id Nat a a"
        , ""
        , "constant :: Nat -> Bool"
        , "constant n = True"
        , ""
        , "respectConstant :: (a b :: Nat) -> Related a b -> Id Bool (constant a) (constant b)"
        , "respectConstant a b h = Refl Bool True"
        , ""
        ]

-- | programs that must check in the elaborator and in the core.
acceptedProbes :: [(String, Text)]
acceptedProbes =
    [ ("a lambda that applies a variable equals the variable", "etaVariable :: (f :: Nat -> Nat) -> Id (Nat -> Nat) (\\(x :: Nat) -> f x) f\netaVariable f = Refl (Nat -> Nat) f\n")
    , ("the variable equals the lambda that applies it", "etaFlipped :: (f :: Nat -> Nat) -> Id (Nat -> Nat) f (\\(x :: Nat) -> f x)\netaFlipped f = Refl (Nat -> Nat) f\n")
    , ("a dependent function", "etaDependent :: (family :: Nat -> Type) -> (f :: (n :: Nat) -> family n) -> Id ((n :: Nat) -> family n) (\\(n :: Nat) -> f n) f\netaDependent family f = Refl ((n :: Nat) -> family n) f\n")
    , ("two nested lambdas", "etaTwice :: (f :: Nat -> Nat -> Nat) -> Id (Nat -> Nat -> Nat) (\\(x :: Nat) -> \\(y :: Nat) -> f x y) f\netaTwice f = Refl (Nat -> Nat -> Nat) f\n")
    , ("a lambda that applies a partial application", "etaPartial :: (f :: Nat -> Nat -> Nat) -> (x :: Nat) -> Id (Nat -> Nat) (\\(y :: Nat) -> f x y) (f x)\netaPartial f x = Refl (Nat -> Nat) (f x)\n")
    , ("a lambda that applies a definition", "etaDefinition :: Id (Nat -> Nat) (\\(x :: Nat) -> double x) double\netaDefinition = Refl (Nat -> Nat) double\n")
    , ("a lambda that applies a constructor", "etaConstructor :: Id (Nat -> Nat) (\\(x :: Nat) -> Succ x) Succ\netaConstructor = Refl (Nat -> Nat) Succ\n")
    , ("a lambda that applies a stuck case", "etaStuck :: (n :: Nat) -> Id (Nat -> Nat) (\\(x :: Nat) -> pickFunction n x) (pickFunction n)\netaStuck n = Refl (Nat -> Nat) (pickFunction n)\n")
    , ("a lambda whose body is a proof", "etaProof :: (p :: (n :: Nat) -> Choice) -> Id ((n :: Nat) -> Choice) (\\(n :: Nat) -> p n) p\netaProof p = Refl ((n :: Nat) -> Choice) p\n")
    , ("an index that is a lambda", "castIndex :: (f :: Nat -> Nat) -> Indexed f -> Indexed (\\(x :: Nat) -> f x)\ncastIndex f t = t\n")
    , ("an index that is a variable", "castBack :: (f :: Nat -> Nat) -> Indexed (\\(x :: Nat) -> f x) -> Indexed f\ncastBack f t = t\n")
    , ("a match on an equation between a lambda and a variable substitutes the variable", "refineFunction :: (f :: Nat -> Nat) -> Id (Nat -> Nat) (\\(x :: Nat) -> Succ x) f -> Id (Nat -> Nat) Succ f\nrefineFunction f h = case h of { Refl -> Refl (Nat -> Nat) Succ }\n")
    , ("an equation between two functions from soundness", "functionExtensionality :: (f g :: Nat -> Nat) -> FunctionRelation f g -> Id (Nat -> Nat) f g\nfunctionExtensionality f g h = J (Quot (Nat -> Nat) FunctionRelation) (Quot.mk (Nat -> Nat) FunctionRelation f) (\\y _ -> Id (Nat -> Nat) f (\\(x :: Nat) -> applyClass y x)) (Refl (Nat -> Nat) f) (Quot.mk (Nat -> Nat) FunctionRelation g) (Quot.sound (Nat -> Nat) FunctionRelation f g h)\n")
    , ("a lift with a relation left to inference", "liftHole :: Quot Nat Related -> Bool\nliftHole q = Quot.lift Nat _ Bool constant respectConstant q\n")
    , ("a lift with an unwritten domain in the relation", "liftBinder :: Quot Nat Related -> Bool\nliftBinder q = Quot.lift Nat (\\a b -> Related a b) Bool constant respectConstant q\n")
    ]

-- | programs that only the elaborator is asked about, because the core refuses a hole.
elaboratorOnlyProbes :: [(String, Text)]
elaboratorOnlyProbes =
    [ ("a hole under a lambda is solved by the eta rule", "holeEta :: (f :: Nat -> Nat) -> Indexed f -> Nat\nholeEta f t = useIndexed (\\(x :: Nat) -> _ x) t\n")
    ]

-- | programs that must be refused, with text the diagnostic must contain.
rejectedProbes :: [(String, Text, Text)]
rejectedProbes =
    [ ("a lambda that ignores its argument", "notEta :: (f :: Nat -> Nat) -> Id (Nat -> Nat) (\\(x :: Nat) -> f Zero) f\nnotEta f = Refl (Nat -> Nat) f\n", "Type mismatch")
    , ("a lambda that applies another function", "otherFunction :: (f g :: Nat -> Nat) -> Id (Nat -> Nat) (\\(x :: Nat) -> g x) f\notherFunction f g = Refl (Nat -> Nat) f\n", "Type mismatch")
    , ("a lambda that applies its argument twice", "twice :: (f :: Nat -> Nat -> Nat) -> Id (Nat -> Nat -> Nat) (\\(x :: Nat) -> f x x) f\ntwice f = Refl (Nat -> Nat -> Nat) f\n", "Type mismatch")
    , ("a lambda that changes its argument", "changed :: (f :: Nat -> Nat) -> Id (Nat -> Nat) (\\(x :: Nat) -> f (Succ x)) f\nchanged f = Refl (Nat -> Nat) f\n", "Type mismatch")
    , ("two functions that agree on every argument are not definitionally equal", "pointwise :: (f g :: Nat -> Nat) -> FunctionRelation f g -> Id (Nat -> Nat) f g\npointwise f g h = Refl (Nat -> Nat) f\n", "Type mismatch")
    , ("the identity and the successor are different functions", "differ :: Id (Nat -> Nat) (\\(x :: Nat) -> x) Succ\ndiffer = Refl (Nat -> Nat) Succ\n", "Type mismatch")
    , ("an index that is another lambda", "castOther :: (f :: Nat -> Nat) -> Indexed f -> Indexed (\\(x :: Nat) -> Succ (f x))\ncastOther f t = t\n", "Type mismatch")
    , ("an equation between different functions has no empty match", "noFunctions :: Id (Nat -> Nat) (\\(x :: Nat) -> x) Succ -> Void\nnoFunctions h = case h of {}\n", "Non-exhaustive")
    ]

-- | run every probe against a context that already has the prelude.
testEta :: Context -> IO ()
testEta preludeContext = do
    base <- checkText "eta preamble" preludeContext preamble
    assert (verifyCoreContext base == Right ()) "the core rejected the eta preamble"
    mapM_ (assertAccepted base) acceptedProbes
    mapM_ (assertElaborated base) elaboratorOnlyProbes
    mapM_ (assertRejected base) rejectedProbes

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
assertElaborated base (label, source) = checkText label base source >> pure ()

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
