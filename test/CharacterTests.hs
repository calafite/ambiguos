{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-27

{- | a character literal is a Unicode scalar value, so it cannot be a surrogate code point.

a text holds Unicode scalar values and replaces invalid UTF-8 when it is read. the integer-to-character
primitive has a separate total rule: invalid codes become the null character, not the replacement
character. the core still refuses a surrogate written directly as a character literal or pattern.
-}
module CharacterTests (testCharacters) where

import AST (Expression (..), Literal (..), PrimOp (..), PrimType (..), Visibility (..))
import Core.Check (infer)
import Core.Error (CoreError (..))
import Core.Syntax (CaseAlt (..), emptyGlobalEnv)
import qualified Core.Syntax as Core
import Data.Char (chr)
import Data.Either (isLeft, isRight)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import Evaluation (emptyEnvironment, normalize)
import Evaluation.Strict (StrictValue (..), evalStrictClosed)
import Lexer (tokenize)
import LiteralSemantics (characterFromCode)
import Numeric (showHex)
import ProbeSupport (assertProbes)
import Support (assert)
import TypeChecker (Context)

-- | run the checks of the lexer, of the evaluators, of the type checkers and of the core.
testCharacters :: Context -> IO ()
testCharacters preludeContext = do
    mapM_ (\code -> assert (isRight (tokenize (escaped code))) ("the character " ++ showHex code " cannot be written")) scalars
    mapM_ (\code -> assert (isLeft (tokenize (escaped code))) ("the surrogate " ++ showHex code " can be written")) surrogates
    mapM_ (\code -> assert (isLeft (tokenize (inText code))) ("the surrogate " ++ showHex code " can be written in a text")) surrogates
    mapM_ (\code -> assert (characterFromCode (toInteger code) == Just (chr code)) ("no character has the code " ++ showHex code "")) (scalars ++ [0x10FFFF])
    mapM_ (\code -> assert (characterFromCode code == Nothing) ("a character has the code " ++ show code)) (map toInteger surrogates ++ [-1, 0x110000])
    mapM_ testMade invalidCodes
    mapM_ (\code -> assert (normalize emptyEnvironment (madeFrom code) == Literal (LitChar (chr code))) ("the kernel does not make the character " ++ showHex code "")) scalars
    assertProbes preludeContext acceptedProbes refusedProbes
    testCoreLiterals

-- | code points on both sides of the surrogates.
scalars :: [Int]
scalars = [0x41, 0xD7FF, 0xE000, 0xFFFD]

-- | the first, a middle and the last surrogate.
surrogates :: [Int]
surrogates = [0xD800, 0xDABC, 0xDFFF]

-- | invalid integer codes that must become the null character.
invalidCodes :: [Int]
invalidCodes = surrogates ++ [-1, 0x110000]

-- | a character literal with the escape of a code point of four digits.
escaped :: Int -> Text
escaped code = Text.pack ("'\\u" ++ digits code ++ "'")

-- | a text literal with the same escape.
inText :: Int -> Text
inText code = Text.pack ("\"a\\u" ++ digits code ++ "\"")

-- | a code point in four hexadecimal digits.
digits :: Int -> String
digits code = reverse (take 4 (reverse (showHex code "") ++ repeat '0'))

-- | the operation maps invalid codes to the null character in both evaluators.
testMade :: Int -> IO ()
testMade code = do
    let made = madeFrom code
        ran = evalStrictClosed 1000 Map.empty Set.empty made
    assert (normalize emptyEnvironment made == Literal (LitChar '\0')) ("the kernel did not map invalid code " ++ show code ++ " to null")
    assert (case ran of Right (SValLit (LitChar '\0'), _) -> True; _ -> False) ("a run did not map invalid code " ++ show code ++ " to null")

-- | the operation that makes a character, applied to a code point.
madeFrom :: Int -> Expression
madeFrom = Application Explicit (PrimOp IntToChar) . Literal . LitInt . toInteger

-- | ordinary characters still pack into a text.
acceptedProbes :: [(String, Text)]
acceptedProbes =
    [ ("the replacement character", "packed :: Id (List Char) ('\\uFFFD' : []) \"\\uFFFD\"\npacked = Refl (List Char) \"\\uFFFD\"\n")
    , ("the last character before the surrogates", "packed :: Id (List Char) ('\\uD7FF' : 'a' : []) \"\\uD7FFa\"\npacked = Refl (List Char) \"\\uD7FFa\"\n")
    , ("an invalid code becomes null", "made :: Id Char (primIntToChar 55296) '\\0'\nmade = Refl Char '\\0'\n")
    , ("an invalid code in a list becomes null", "packed :: Id (List Char) (primIntToChar 55296 : []) ('\\0' : [])\npacked = Refl (List Char) ('\\0' : [])\n")
    ]

-- | an invalid integer code maps to null instead of the replacement character.
refusedProbes :: [(String, Text, Text)]
refusedProbes =
    [ ("a made surrogate", "made :: Id Char (primIntToChar 55296) '\\uFFFD'\nmade = Refl Char '\\uFFFD'\n", "Type mismatch")
    , ("a made surrogate in a list", "packed :: Id (List Char) (primIntToChar 55296 : []) ('\\uFFFD' : [])\npacked = Refl (List Char) ('\\uFFFD' : [])\n", "Type mismatch")
    , ("a made surrogate in a text", "packed :: Id (List Char) (primCharToString (primIntToChar 55296)) \"\\uFFFD\"\npacked = Refl (List Char) \"\\uFFFD\"\n", "Type mismatch")
    ]

-- | the core gives no type to a surrogate, as a term and as a pattern.
testCoreLiterals :: IO ()
testCoreLiterals = do
    mapM_ (\code -> assert (infer emptyGlobalEnv [] (character code) == Right charType) ("the core refuses the character " ++ showHex code "")) scalars
    mapM_ (\code -> assert (infer emptyGlobalEnv [] (character code) == Left (InvalidCharacter code)) ("the core gives a type to the surrogate " ++ showHex code "")) surrogates
    assert (infer emptyGlobalEnv [] (match 0xD800) == Left (InvalidCharacter 0xD800)) "the core accepts a surrogate as a pattern"
    assert (isRight (infer emptyGlobalEnv [] (match 0x42))) "the core refuses a character as a pattern"
  where
    charType = Core.PrimitiveType PTChar
    character = Core.Literal . LitChar . chr
    match code = Core.Case (character 0x41) (Core.Lambda Explicit charType charType) [LiteralAlt (LitChar (chr code)) (character 0x41), DefaultAlt (character 0x41)]
