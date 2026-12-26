{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-26

{- | the clauses of a function, the branches of a case and a run mean the same.

clauses and nested patterns are compiled to flat matches for the checkers, and a run reads them as they
are written. a compilation that takes two literals for one, or a guard for true because of its name, makes
the core compute another value than the run whose result it believes.
-}
module ClauseMeaningTests (testClauseMeaning) where

import AST (Identifier (..))
import Core.Lower (lowerCheckedContext)
import Core.Syntax (GlobalEnv (..), GlobalRef (..), Term (..))
import Core.Validate (validateClosedGlobalEnv)
import Data.Either (isLeft)
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import qualified Data.Text as Text
import qualified Data.Text.IO as TextIO
import ProbeSupport (assertAccepted, assertProbes, assertRejected, checkText)
import Support (assert, orFail)
import TypeChecker (Context, emptyContext)

-- | zeros, guards and forged facts, over the prelude and in files of their own.
testClauseMeaning :: Context -> IO ()
testClauseMeaning preludeContext = do
    assertProbes preludeContext truePrograms falsePrograms
    assertProbes emptyContext ownTruePrograms ownFalsePrograms
    _ <- checkText "an equation between the zeros is impossible" preludeContext "apart :: Id Float 0.0 (-0.0) -> Void\napart p = case p of {}\n"
    assertRejected preludeContext ("an integer pattern cannot hide a later float clause", mixedLiteralFalse, "Type mismatch")
    assertRejected preludeContext ("a float literal stays invalid in an integer column", invalidIntLiteral, "Type mismatch")
    assertAccepted preludeContext ("integer and float patterns agree in clauses and a case", mixedLiteralTrue)
    testFloatPatterns preludeContext
    testInferredNumericPatterns preludeContext
    testComputedFact preludeContext

-- | the integer and float literals cannot share an integer pattern column.
invalidIntLiteral :: Text
invalidIntLiteral =
    Text.unlines
        [ "integerOnly :: Int -> Bool"
        , "integerOnly 0 = True"
        , "integerOnly 0.0 = False"
        , "integerOnly _ = True"
        ]

-- | the clauses and case retain the first matching float result.
mixedLiteralTrue :: Text
mixedLiteralTrue =
    Text.unlines
        [ "mixed :: Float -> Bool"
        , "mixed 0 | False = False"
        , "mixed 0.0 = True"
        , "mixed _ = False"
        , ""
        , "byCase :: Float -> Bool"
        , "byCase value = case value of { 0 | False -> False; 0.0 -> True; _ -> False }"
        , ""
        , "clauseProof :: Id Bool (mixed 0.0) True"
        , "clauseProof = Refl Bool True"
        , "caseProof :: Id Bool (byCase 0.0) True"
        , "caseProof = Refl Bool True"
        , ""
        , "roundedClauses :: Bool -> Float -> Bool"
        , "roundedClauses b 9007199254740992 | b = False"
        , "roundedClauses _ 9007199254740993 = True"
        , "roundedClauses _ _ = False"
        , ""
        , "roundedCase :: Bool -> Float -> Bool"
        , "roundedCase b value = case value of { 9007199254740992 | b -> False; 9007199254740993 -> True; _ -> False }"
        , "roundedClauseProof :: Id Bool (roundedClauses False 9007199254740992.0) True"
        , "roundedClauseProof = Refl Bool True"
        , "roundedCaseProof :: Id Bool (roundedCase False 9007199254740992.0) True"
        , "roundedCaseProof = Refl Bool True"
        , ""
        , "inferredClauses 0.0 | False = False"
        , "inferredClauses 0 = True"
        , "inferredClauses _ = False"
        , "inferredProof :: Id Bool (inferredClauses 0.0) True"
        , "inferredProof = Refl Bool True"
        , ""
        , "localInferred :: Float -> Bool"
        , "localInferred value = inner value where { inner 0.0 | False = False; inner 0 = True; inner _ = False }"
        , "localInferredProof :: Id Bool (localInferred 0.0) True"
        , "localInferredProof = Refl Bool True"
        , ""
        , "nested :: Bool"
        , "nested = case Just 0.0 of { Just 0 -> True; _ -> False }"
        , "nestedProof :: Id Bool nested True"
        , "nestedProof = Refl Bool True"
        , ""
        , "guarded :: Bool -> Bool"
        , "guarded _ | 0 <- 0.0 = True"
        , "guarded _ = False"
        , "guardProof :: Id Bool (guarded False) True"
        , "guardProof = Refl Bool True"
        ]

-- | the clauses compile the integer pattern before the matching float clause.
mixedLiteralFalse :: Text
mixedLiteralFalse =
    Text.unlines
        [ "mixed :: Float -> Bool"
        , "mixed 0 | False = False"
        , "mixed 0.0 = True"
        , "mixed _ = False"
        , ""
        , "bad :: Id Bool (mixed 0.0) False"
        , "bad = Refl Bool False"
        ]

-- | a function by clauses and the same function by a case, on two zeros that a comparison of numbers calls equal.
zeros :: Text
zeros =
    Text.unlines
        [ "byClauses :: Maybe Float -> Bool"
        , "byClauses (Just (-0.0)) = False"
        , "byClauses (Just 0.0) = True"
        , "byClauses _ = False"
        , ""
        , "byCase :: Maybe Float -> Bool"
        , "byCase x = case x of { Just (-0.0) -> False; Just 0.0 -> True; _ -> False }"
        , ""
        , "columns :: Float -> Bool -> Nat"
        , "columns 0.0 True = Zero"
        , "columns (-0.0) _ = Succ Zero"
        , "columns 0.0 False = Succ (Succ Zero)"
        , "columns _ _ = Succ (Succ (Succ Zero))"
        , ""
        , "both :: Pair Float Float -> Nat"
        , "both (Pair 0.0 (-0.0)) = Zero"
        , "both (Pair (-0.0) 0.0) = Succ Zero"
        , "both (Pair (whole@(-0.0)) (-0.0)) = Succ (Succ Zero)"
        , "both _ = Succ (Succ (Succ Zero))"
        , ""
        ]

-- | what the functions above give, by computation and by a run.
truePrograms :: [(String, Text)]
truePrograms =
    [ holds "clauses on the positive zero" "Bool" "(byClauses (Just 0.0))" "True"
    , holds "clauses on the negative zero" "Bool" "(byClauses (Just (-0.0)))" "False"
    , holds "a case on the positive zero" "Bool" "(byCase (Just 0.0))" "True"
    , holds "a case on the negative zero" "Bool" "(byCase (Just (-0.0)))" "False"
    , holds "two columns, the third clause" "Nat" "(columns 0.0 False)" "(Succ (Succ Zero))"
    , holds "two columns, the second clause" "Nat" "(columns (-0.0) True)" "(Succ Zero)"
    , holds "two zeros, the second clause" "Nat" "(both (Pair (-0.0) 0.0))" "(Succ Zero)"
    , holds "two zeros, the third clause" "Nat" "(both (Pair (-0.0) (-0.0)))" "(Succ (Succ Zero))"
    , holds "two zeros, no clause" "Nat" "(both (Pair 0.0 0.0))" "(Succ (Succ (Succ Zero)))"
    , ("a run of the clauses", zeros <> "yes :: Id Bool (byClauses (Just 0.0)) True\nyes = byRun (byClauses (Just 0.0))\n")
    , ("a guard of the prelude", "pick :: Bool -> Nat\npick b\n    | b = Zero\n    | otherwise = Succ Zero\n\nyes :: Id Nat (pick False) (Succ Zero)\nyes = Refl Nat (pick False)\n")
    , ("a guard that is an own name for true", "always :: Bool\nalways = True\n\npick :: Bool -> Nat\npick b\n    | b = Zero\n    | always = Succ Zero\n\nyes :: Id Nat (pick False) (Succ Zero)\nyes = Refl Nat (pick False)\n")
    ]
  where
    holds label resultType value expected = (label, zeros <> "yes :: Id " <> resultType <> " " <> value <> " " <> expected <> "\nyes = Refl " <> resultType <> " " <> value <> "\n")

-- | what a compilation that merges the zeros would prove.
falsePrograms :: [(String, Text, Text)]
falsePrograms =
    [ claims "clauses on the positive zero" "Bool" "(byClauses (Just 0.0))" "False"
    , claims "a case on the positive zero" "Bool" "(byCase (Just 0.0))" "False"
    , claims "two columns" "Nat" "(columns 0.0 False)" "(Succ Zero)"
    , claims "two zeros" "Nat" "(both (Pair (-0.0) 0.0))" "(Succ (Succ (Succ Zero)))"
    , ("an equation between a zero and itself is impossible", "apart :: Id Float 0.0 0.0 -> Void\napart p = case p of {}\n", "")
    , ("the zeros are one number", "same :: Id Float 0.0 (-0.0)\nsame = Refl Float 0.0\n", "Type mismatch")
    ]
  where
    claims label resultType value wrong = (label, zeros <> "no :: Id " <> resultType <> " " <> value <> " " <> wrong <> "\nno = Refl " <> resultType <> " " <> value <> "\n", "Type mismatch")

-- | a file without the prelude, in which the usual name of the last guard is false.
ownGuard :: Text
ownGuard =
    Text.unlines
        [ "data Bool = False | True"
        , ""
        , "otherwise = False"
        , ""
        , "byClauses :: Bool -> Bool"
        , "byClauses True | otherwise = False"
        , "byClauses _ = True"
        , ""
        , "byCase :: Bool -> Bool"
        , "byCase b = case b of { True | otherwise -> False; _ -> True }"
        , ""
        ]

-- | the functions fall through the guard that is false.
ownTruePrograms :: [(String, Text)]
ownTruePrograms =
    [ ("clauses with a guard that is false", ownGuard <> "yes :: Id Bool (byClauses True) True\nyes = Refl Bool (byClauses True)\n")
    , ("a run of clauses with a guard that is false", ownGuard <> "yes :: Id Bool (byClauses True) True\nyes = byRun (byClauses True)\n")
    , ("a run of a case with a guard that is false", ownGuard <> "yes :: Id Bool (byCase True) True\nyes = byRun (byCase True)\n")
    , ("a case with a guard that is false", ownGuard <> "yes :: Id Bool (byCase True) True\nyes = Refl Bool (byCase True)\n")
    ]

-- | what a compilation that takes the guard for true would prove or accept.
ownFalsePrograms :: [(String, Text, Text)]
ownFalsePrograms =
    [ ("clauses with a guard that is false", ownGuard <> "no :: Id Bool (byClauses True) False\nno = Refl Bool (byClauses True)\n", "Type mismatch")
    , ("a case with a guard that is false", ownGuard <> "no :: Id Bool (byCase True) False\nno = Refl Bool (byCase True)\n", "Type mismatch")
    ]

{- | runs the saved programs about integer patterns in float columns.
each true proof must be accepted by both checkers, and each false proof must be refused.
-}
testFloatPatterns :: Context -> IO ()
testFloatPatterns context = do
    programs <- traverse readFloatPair floatPatternNames
    let accepted = [(name <> " true proof", trueSource) | (name, trueSource, _) <- programs]
        refused = [(name <> " false proof", falseSource, "") | (name, _, falseSource) <- programs]
    assertProbes context accepted refused

-- | names the fourteen pairs of saved integer/float pattern programs.
floatPatternNames :: [String]
floatPatternNames =
    [ "alias"
    , "bigints"
    , "bigints_nested"
    , "case_nested"
    , "column2"
    , "column2_nested"
    , "mix"
    , "mix_rev"
    , "negative"
    , "nested"
    , "patguard"
    , "polydata"
    , "three"
    , "where"
    ]

-- | loads both proofs for one saved pattern program.
readFloatPair :: String -> IO (String, Text, Text)
readFloatPair name = do
    trueSource <- readFloatSource name "T"
    falseSource <- readFloatSource name "F"
    pure (name, trueSource, falseSource)

-- | reads one saved source after removing its import, already present in the test context.
readFloatSource :: String -> String -> IO Text
readFloatSource name result = withoutPrelude <$> TextIO.readFile ("test/fixtures/intfloat2/" ++ name ++ "__" ++ result ++ ".amb")

-- | removes the prelude import from a fixture that is checked with the existing prelude context.
withoutPrelude :: Text -> Text
withoutPrelude = Text.unlines . filter (/= "import prelude") . Text.lines

{- | checks nested numeric literals in unannotated clause telescopes.
accepted programs must pass both the elaborator and the core, and mixed numeric types keep their diagnostic.
-}
testInferredNumericPatterns :: Context -> IO ()
testInferredNumericPatterns context = assertProbes context accepted refused
  where
    accepted =
        [ ("a number inside a tuple", Text.unlines ["h (0, True) = Succ Zero", "h _ = Zero"])
        , ("the tuple control with no number", Text.unlines ["h (True, True) = Succ Zero", "h _ = Zero"])
        , ("g6 numeric patterns remain accepted", Text.unlines ["k 0 = Succ Zero", "k _ = Zero", "j (Just 0) = Succ Zero", "j _ = Zero", "l (0 : _) = Succ Zero", "l _ = Zero", "m 0 True = Succ Zero", "m _ _ = Zero"])
        , ("numbers inside nested tuples", Text.unlines ["h ((0, True), (False, 0)) = Succ Zero", "h _ = Zero"])
        , ("a number inside a data constructor with two parameters", Text.unlines ["h (Pair 0 True) = Succ Zero", "h _ = Zero"])
        , ("a number inside a list constructor", Text.unlines ["h (0 : _) = Succ Zero", "h _ = Zero"])
        , ("a number inside an as-pattern", Text.unlines ["h whole@(0, True) = Succ Zero", "h _ = Zero"])
        , ("a number in a later clause", Text.unlines ["h [] = Zero", "h (0 : _) = Succ Zero", "h _ = Zero"])
        , ("a number in a recursive definition", Text.unlines ["h Zero (0, True) = Zero", "h (Succ n) value = Succ (h n value)", "h _ _ = Zero"])
        , ("a number in mutually recursive definitions", Text.unlines ["evenCase Zero (0, True) = True", "evenCase (Succ n) value = oddCase n value", "evenCase _ _ = False", "oddCase Zero (0, True) = False", "oddCase (Succ n) value = evenCase n value", "oddCase _ _ = True"])
        , ("a number in an unannotated local definition", Text.unlines ["outer input = inner input where", "    inner (0, True) = Succ Zero", "    inner _ = Zero"])
        , ("a second column constrained by the function column", Text.unlines ["applyAt function 0 = function 0", "applyAt _ _ = Zero"])
        , ("a variable and number in one tuple", Text.unlines ["p (x, 0) = x", "p (_, _) = Zero"])
        ]
    refused =
        [ ("mixed integer and float tuple patterns keep their type mismatch", Text.unlines ["h (0, True) = Succ Zero", "h (0.0, False) = Zero", "h _ = Zero"], "Expected: Int  |  Actual: Float")
        ]

{- | the core computes the statement of a run fact when it can, and refuses the fact when it finds false.
the facts are put into the lowered module, so neither the elaborator nor the run takes part. a run that
is too long for the core is what these facts are for, so the core only has nothing to say about it.
-}
testComputedFact :: Context -> IO ()
testComputedFact preludeContext = do
    checked <- checkText "the module of the fact" preludeContext "flag :: Bool\nflag = True\n\nother :: Bool\nother = not flag\n\ncountDown :: Int -> Int\ncountDown n = if n <= 0 then n else countDown (n - 1)\n\nlong :: Bool\nlong = countDown 5000 == 0\n\nstuck :: Bool -> Bool\nstuck b = b\n"
    environment <- orFail "the lowered module of the fact" (lowerCheckedContext checked)
    let verdict name = validateClosedGlobalEnv environment{globalRunFacts = Map.singleton (Identifier "fact") (Global (DefinitionRef (Identifier name)))}
    assert (verdict "flag" == Right ()) ("a true fact is refused: " ++ show (verdict "flag"))
    assert (verdict "long" == Right ()) ("a fact that the core cannot compute is refused: " ++ show (verdict "long"))
    assert (isLeft (verdict "other")) "a fact that the core computes to false is believed"
    assert (isLeft (verdict "stuck")) "a fact about a function is believed"
