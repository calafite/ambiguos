{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-23
module RunCastTests (testRunCasts) where

import AST (Expression (..), Literal (..))
import Data.Text (Text)
import qualified Data.Text as Text
import Evaluation (Value (..), evaluate, executeIO, normalize)
import Parser (parseExpression, parseProgram)
import Support (assert, orFail)
import TypeChecker (Context (..), checkStatements, synthesize)
import TypeChecker.RunEnvironment (runtimeEnvironment)

-- | the declarations the probes build on: a parity quotient, a proof from soundness between two
-- classes, and values of several types that are moved along that proof.
preamble :: Text
preamble =
    Text.unlines
        [ "parity :: Nat -> Bool"
        , "parity Zero = True"
        , "parity (Succ n) = not (parity n)"
        , ""
        , "SameParity :: Nat -> Nat -> Prop"
        , "SameParity a b = Id Bool (parity a) (parity b)"
        , ""
        , "two :: Nat"
        , "two = Succ (Succ Zero)"
        , ""
        , "classOf :: Nat -> Quot Nat SameParity"
        , "classOf n = Quot.mk Nat SameParity n"
        , ""
        , "sound :: Id (Quot Nat SameParity) (classOf Zero) (classOf two)"
        , "sound = Quot.sound Nat SameParity Zero two (Refl Bool True)"
        , ""
        , "castString :: String"
        , "castString = J (Quot Nat SameParity) (classOf Zero) (\\y _ -> String) \"hello\" (classOf two) sound"
        , ""
        , "castNumber :: Int"
        , "castNumber = J (Quot Nat SameParity) (classOf Zero) (\\y _ -> Int) 42 (classOf two) sound"
        , ""
        , "castFunction :: Nat -> String"
        , "castFunction = J (Quot Nat SameParity) (classOf Zero) (\\y _ -> Nat -> String) (\\n -> \"function\") (classOf two) sound"
        , ""
        , "castInFunction :: Nat -> String"
        , "castInFunction n = J (Quot Nat SameParity) (classOf Zero) (\\y _ -> String) (if parity n then \"even\" else \"odd\") (classOf two) sound"
        , ""
        , "castPartial :: (y :: Quot Nat SameParity) -> Id (Quot Nat SameParity) (classOf Zero) y -> String"
        , "castPartial = J (Quot Nat SameParity) (classOf Zero) (\\y _ -> String) \"partial\""
        , ""
        , "matchAny :: (a b :: Quot Nat SameParity) -> Id (Quot Nat SameParity) a b -> String"
        , "matchAny a b h = case h of { Refl -> \"moved\" }"
        , ""
        , "matchFromSoundness :: String"
        , "matchFromSoundness = matchAny (classOf Zero) (classOf two) sound"
        , ""
        , "main :: IO String"
        , "main = primIOPure castString"
        , ""
        ]

-- | values that must be computed by a run, with the text each one must give.
computedProbes :: [(String, Text, Text)]
computedProbes =
    [ ("a cast of a string along soundness", "castString", "hello")
    , ("a cast of a function along soundness", "castFunction Zero", "function")
    , ("a cast inside a function", "castInFunction two", "even")
    , ("a partly applied cast", "castPartial (classOf two) sound", "partial")
    , ("a match on reflexivity given a proof from soundness", "matchFromSoundness", "moved")
    ]

-- | run every probe against a context that already has the prelude.
testRunCasts :: Context -> IO ()
testRunCasts preludeContext = do
    statements <- orFail "run cast preamble parse" (parseProgram preamble)
    (base, _, _) <- orFail "run cast preamble" (checkStatements preludeContext statements)
    mapM_ (assertComputed base) computedProbes
    assertNumber base
    assertIO base
    assertLogicalStaysStuck base
    assertPreludeUnchanged base

-- | elaborate an expression of a program.
elaborate :: Context -> Text -> IO Expression
elaborate context source = do
    expression <- orFail (Text.unpack source ++ " parse") (parseExpression source)
    (elaborated, _, _) <- orFail (Text.unpack source ++ " elaboration") (synthesize context expression)
    pure elaborated

-- | assert that a run computes a string value.
assertComputed :: Context -> (String, Text, Text) -> IO ()
assertComputed base (label, source, expected) = do
    elaborated <- elaborate base source
    let value = evaluate (runtimeEnvironment base) elaborated
    assert (value == VLit (LitString expected)) (label ++ ": a run gave " ++ describeValue value)

-- | assert that a run computes a number moved along soundness.
assertNumber :: Context -> IO ()
assertNumber base = do
    elaborated <- elaborate base "castNumber"
    let value = evaluate (runtimeEnvironment base) elaborated
    assert (value == VLit (LitInt 42)) ("a cast of a number: a run gave " ++ describeValue value)

-- | assert that an action in the monad of programs finishes with a value that went through a cast.
assertIO :: Context -> IO ()
assertIO base = do
    elaborated <- elaborate base "main"
    result <- executeIO (evaluate (runtimeEnvironment base) elaborated)
    assert (result == VLit (LitString "hello")) ("the main action gave " ++ describeValue result)

-- | assert that the conversion of the checker keeps the same terms stuck.
assertLogicalStaysStuck :: Context -> IO ()
assertLogicalStaysStuck base = mapM_ stuck ["castString", "castNumber", "castFunction Zero", "matchFromSoundness"]
  where
    stuck source = do
        elaborated <- elaborate base source
        let value = normalize (contextEnv base) elaborated
        assert (not (isLiteral value)) (Text.unpack source ++ " must stay stuck in conversion")
    isLiteral expression = case expression of
        Literal _ -> True
        _ -> False

-- | assert that the environment of a run agrees with the environment of the checker on code without casts.
assertPreludeUnchanged :: Context -> IO ()
assertPreludeUnchanged base = mapM_ same ["length [1, 2, 3]", "not True", "parity two", "[parity two, parity Zero]"]
  where
    same source = do
        elaborated <- elaborate base source
        let run = evaluate (runtimeEnvironment base) elaborated
            checker = evaluate (contextRuntimeEnv base) elaborated
        assert (run == checker) (Text.unpack source ++ ": a run and the checker environment disagree: " ++ describeValue run ++ " and " ++ describeValue checker)

-- | name a value briefly, since a stuck value would print its whole environment.
describeValue :: Value -> String
describeValue value = case value of
    VLit literal -> show literal
    VCon name _ -> "the constructor " ++ show name
    VNeutral _ -> "a stuck term"
    _ -> "a value that is not a literal"
