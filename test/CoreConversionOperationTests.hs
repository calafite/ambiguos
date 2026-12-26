{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-26

{- | operations on characters, texts, truth values and natural numbers in the core.

the elaborator computes them while it checks a program, so the core has to reach the same value or it
refuses a valid program. every value here is asked of the kernel, of the core and of a run, and the core
is also tried alone on arguments that are not known, where nothing may be computed.
-}
module CoreConversionOperationTests (testCoreConversionOperations) where

import AST (Identifier (..), Literal (..), PrimOp (..), PrimType (..), Visibility (..))
import Core.Check (convertibleIn)
import Core.Syntax (GlobalEnv (..), GlobalRef (..), Term (..), emptyGlobalEnv)
import Core.Term (applyMany)
import Data.Text (Text)
import ProbeSupport (assertProbes)
import StandardData (standardData, standardDataOrder)
import Support (assert)
import TypeChecker (Context)

-- | run the programs, then the core alone.
testCoreConversionOperations :: Context -> IO ()
testCoreConversionOperations preludeContext = do
    assertProbes preludeContext (map accepted computations) (map refused computations)
    testUnknownArguments

-- | a type, a term of it, its value, another value, and a test that the two values are the same in a run.
data Computation = Computation
    { computationType :: Text
    , computationTerm :: Text
    , computationValue :: Text
    , computationOther :: Text
    , computationTest :: Text
    }

-- | every operation, also at the ends of a text and on arguments that have to be computed first.
computations :: [Computation]
computations =
    [ Computation "Int" "primNatToInt (Succ (addition (Succ Zero) Zero))" "2" "1" "primIntEq"
    , Computation "Int" "primNatToInt Zero" "0" "1" "primIntEq"
    , Computation "Int" "primCharToInt 'a'" "97" "98" "primIntEq"
    , Computation "Char" "primIntToChar (primIntAdd 90 7)" "'a'" "'b'" "primCharEq"
    , Computation "Bool" "primCharEq 'a' 'a'" "True" "False" "primBoolEq"
    , Computation "Bool" "primCharEq 'a' 'b'" "False" "True" "primBoolEq"
    , Computation "Bool" "primBoolEq True True" "True" "False" "primBoolEq"
    , Computation "Bool" "primBoolEq False False" "True" "False" "primBoolEq"
    , Computation "Bool" "primBoolEq True False" "False" "True" "primBoolEq"
    , Computation "Bool" "primBoolEq False (primIntLt 0 1)" "False" "True" "primBoolEq"
    , Computation "List Char" "primStringAppend \"ab\" (primStringAppend \"\" \"c\")" "\"abc\"" "\"ab\"" "primStringEq"
    , Computation "Bool" "primStringEq \"ab\" \"ab\"" "True" "False" "primBoolEq"
    , Computation "Bool" "primStringEq \"ab\" \"a\"" "False" "True" "primBoolEq"
    , Computation "Int" "primStringLength \"abc\"" "3" "2" "primIntEq"
    , Computation "Int" "primStringLength \"\"" "0" "1" "primIntEq"
    , Computation "List Char" "primStringSlice \"abc\" 1" "\"bc\"" "\"c\"" "primStringEq"
    , Computation "List Char" "primStringSlice \"abc\" 9" "\"\"" "\"c\"" "primStringEq"
    , Computation "List Char" "primStringSlice \"abc\" (primIntSub 0 2)" "\"abc\"" "\"c\"" "primStringEq"
    , Computation "List Char" "primStringToList \"ab\"" "\"ab\"" "\"b\"" "primStringEq"
    , Computation "List Char" "primListToString ('a' : \"b\")" "\"ab\"" "\"b\"" "primStringEq"
    , Computation "Int" "primStringLength (append \"y\" \"z\")" "2" "1" "primIntEq"
    , Computation "List Char" "primStringAppend \"x\" (append \"y\" \"z\")" "\"xyz\"" "\"xy\"" "primStringEq"
    , Computation "List Char" "primStringAppend (append \"y\" \"z\") \"x\"" "\"yzx\"" "\"yz\"" "primStringEq"
    , Computation "Bool" "primStringEq (append \"y\" \"z\") \"yz\"" "True" "False" "primBoolEq"
    , Computation "List Char" "primStringToList (append \"y\" \"z\")" "\"yz\"" "\"y\"" "primStringEq"
    , Computation "List Char" "primIntToString (primIntSub 3 15)" "\"-12\"" "\"12\"" "primStringEq"
    , Computation "List Char" "primCharToString 'a'" "\"a\"" "\"\"" "primStringEq"
    , Computation "Maybe Char" "primStringIndex \"abc\" 1" "(Just 'b')" "(Just 'a')" "sameOptional"
    , Computation "Maybe Char" "primStringIndex \"abc\" 3" "Nothing" "(Just 'c')" "sameOptional"
    , Computation "Maybe Char" "primStringIndex \"abc\" (primIntSub 0 1)" "Nothing" "(Just 'a')" "sameOptional"
    ]

-- | a program with the equation between a term and a value, by computation and by a run.
program :: Computation -> Text -> Text
program computation value =
    "sameOptional :: Maybe Char -> Maybe Char -> Bool\nsameOptional (Just a) (Just b) = primCharEq a b\nsameOptional Nothing Nothing = True\nsameOptional _ _ = False\n\n"
        <> ("ran :: Id Bool (" <> tested <> ") True\nran = byRun (" <> tested <> ")\n\n")
        <> ("same :: Id (" <> computationType computation <> ") (" <> computationTerm computation <> ") " <> value <> "\nsame = Refl\n")
  where
    tested = computationTest computation <> " (" <> computationTerm computation <> ") " <> computationValue computation

-- | the equation with the value.
accepted :: Computation -> (String, Text)
accepted computation = (show (computationTerm computation), program computation (computationValue computation))

-- | the equation with another value.
refused :: Computation -> (String, Text, Text)
refused computation = (show (computationTerm computation), program computation (computationOther computation), "Type mismatch")

-- | an operation on an argument that is not known waits, and so does a character that does not exist.
testUnknownArguments :: IO ()
testUnknownArguments = do
    assert (agree (operation NatToInt [successor zero]) (Literal (LitInt 1))) "a number is not computed"
    assert (waits (operation NatToInt [successor unknown]) (Literal (LitInt 1))) "a number that is not known is computed"
    assert (waits (operation IntToChar [Literal (LitInt 0xD800)]) (Literal (LitChar '\xFFFD'))) "a surrogate is made"
    assert (agree (operation StringLength [cell (Literal (LitChar 'a')) (text "b")]) (Literal (LitInt 2))) "a text that is written as a list has no length"
    assert (waits (operation StringLength [cell (Literal (LitChar 'a')) unknown]) (Literal (LitInt 1))) "a text with an unknown rest has a length"
    assert (waits (operation StringEq [cell unknown (text ""), text "a"]) (constructor "Bool" "True")) "a text with an unknown character is compared"
  where
    agree left right = convertibleIn environment [] left right == Right True
    waits term value = convertibleIn environment [] term value == Right False && agree term term
    operation primitive arguments = applyMany (PrimitiveOp primitive) (map ((,) Explicit) arguments)
    constructor owner name = Global (ConstructorRef (Identifier owner) (Identifier name))
    zero = constructor "Nat" "Zero"
    successor number = Application Explicit (constructor "Nat" "Succ") number
    unknown = Global (DefinitionRef (Identifier "unknown"))
    text = Literal . LitString
    cell first rest = applyMany (constructor "List" ":") [(Implicit, PrimitiveType PTChar), (Explicit, first), (Explicit, rest)]
    environment = emptyGlobalEnv{globalDataDeclarations = standardData, globalDataConstructorOrder = standardDataOrder}
