{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-25

{- | an operator means what the program declares for it.

the elaborator reads an operator between two integers as a primitive operation. a program that declares
the operator itself, as a function or as the method of a class of its own, has to get its declaration in
every way of writing a use: a proof about the operator would else speak of another function than the one
that is written. a declaration that is the primitive operation keeps what the checkers know of it.
-}
module OperatorMeaningTests (testOperatorMeaning) where

import Data.Text (Text)
import qualified Data.Text as Text
import ProbeSupport (assertProbes)
import TypeChecker (Context, emptyContext)

-- | run the probes without a prelude, where every operator is free, and with it, where the power is.
testOperatorMeaning :: Context -> IO ()
testOperatorMeaning preludeContext = do
    assertProbes emptyContext (map own declarations ++ recursions ++ otherOperands ++ negations) (concatMap primitive declarations ++ refusedPrograms)
    assertProbes preludeContext [own power] (primitive power)
  where
    own declaration = (declarationLabel declaration, program declaration declarationValue (map sameEquation uses ++ map runEquation uses))
    primitive declaration =
        [ (declarationLabel declaration ++ " as the primitive operation: " ++ Text.unpack (use "+"), program declaration declarationOther [equation use], refusal)
        | (equation, refusal) <- [(sameEquation, "Type mismatch"), (runEquation, "did not evaluate to True")]
        , use <- uses
        ]
    power = asFunction "" ("^", "Int", "77", "125")

-- | an operator with its declaration, the type of its result, what the declaration gives for five and three, and what the primitive gives.
data Declaration = Declaration
    { declarationLabel :: String
    , declarationSource :: Text
    , declarationOperator :: Text
    , declarationResult :: Text
    , declarationValue :: Text
    , declarationOther :: Text
    }

-- | every operator that a primitive stands for, declared in both ways with a constant that the primitive does not give.
declarations :: [Declaration]
declarations = [declare standardTypes operator | declare <- [asFunction, asMethod], operator <- operators]
  where
    operators =
        [(name, "Int", "77", value) | (name, value) <- [("+", "8"), ("-", "2"), ("*", "15"), ("/", "1"), ("%", "2"), ("^", "125")]]
            ++ [(name, "Bool", value, other) | (name, value, other) <- [("==", "True", "False"), ("/=", "False", "True"), ("<", "True", "False"), ("<=", "True", "False"), (">", "False", "True"), (">=", "False", "True")]]

-- | the datatypes that a program without a prelude needs here.
standardTypes :: Text
standardTypes = "data Bool = False | True\n\nnot :: Bool -> Bool\nnot True = False\nnot False = True\n\n"

-- | an operator that is declared as a function.
asFunction :: Text -> (Text, Text, Text, Text) -> Declaration
asFunction preamble (name, result, value, other) =
    Declaration (Text.unpack name ++ " as a function") (preamble <> Text.unlines [named <> " :: Int -> Int -> " <> result, named <> " a b = " <> value, ""]) name result value other
  where
    named = "(" <> name <> ")"

-- | an operator that is declared as the method of a class with an instance for integers.
asMethod :: Text -> (Text, Text, Text, Text) -> Declaration
asMethod preamble (name, result, value, other) =
    Declaration (Text.unpack name ++ " as a method") (preamble <> Text.unlines ["class Meaning a where", "    " <> named <> " :: a -> a -> " <> (if result == "Int" then "a" else result), "", "instance Meaning Int where", "    " <> named <> " = \\a b -> " <> value, ""]) name result value other
  where
    named = "(" <> name <> ")"

-- | every way to write a use of an operator between five and three.
uses :: [Text -> Text]
uses =
    [ \name -> "5 " <> name <> " 3"
    , \name -> "(" <> name <> ") 5 3"
    , \name -> "use (" <> name <> ") 5 3"
    , \name -> "use (\\x y -> x " <> name <> " y) 5 3"
    , \name -> "use (\\x -> (x " <> name <> ")) 5 3"
    ]

-- | an equation, given its name, the type of its two sides, a term and its value.
type Equation = Text -> Text -> Text -> Text -> [Text]

-- | an equation that holds by computation or not at all.
sameEquation :: (Text -> Text) -> (Text -> Text, Equation)
sameEquation use = (use, \name result term value -> [name <> " :: Id " <> result <> " (" <> term <> ") " <> value, name <> " = Refl", ""])

-- | the same equation through a run.
runEquation :: (Text -> Text) -> (Text -> Text, Equation)
runEquation use = (use, equation)
  where
    equation name result term value =
        let same = (if result == "Int" then "primIntEq" else "primBoolEq") <> " (" <> term <> ") " <> value
         in [name <> " :: Id Bool (" <> same <> ") True", name <> " = byRun (" <> same <> ")", ""]

-- | a declaration of an operator with equations about uses of it, which all give one value.
program :: Declaration -> (Declaration -> Text) -> [(Text -> Text, Equation)] -> Text
program declaration expected equations =
    declarationSource declaration
        <> Text.unlines (["use :: (Int -> Int -> " <> result <> ") -> Int -> Int -> " <> result, "use g x y = g x y", ""] ++ concat (zipWith written [1 :: Int ..] equations))
  where
    result = declarationResult declaration
    written number (use, equation) = equation ("equation" <> Text.pack (show number)) result (use (declarationOperator declaration)) (expected declaration)

-- | recursion on an integer that gets smaller, where the declared operators are the primitive ones.
recursions :: [(String, Text)]
recursions =
    [ ("recursion with operators that nobody declares", standardTypes <> countdown)
    , ("recursion with declared operators that are primitive", standardTypes <> "(-) :: Int -> Int -> Int\n(-) = primIntSub\n\n(>) :: Int -> Int -> Bool\n(>) a b = primIntGt a b\n\n" <> countdown)
    , ("recursion with methods that are primitive", standardTypes <> "class Less a where\n    (-) :: a -> a -> a\n\nclass More a where\n    (>) :: a -> a -> Bool\n\ninstance Less Int where\n    (-) = primIntSub\n\ninstance More Int where\n    (>) = \\a b -> primIntGt a b\n\n" <> countdown)
    ]

-- | a function that counts down to zero.
countdown :: Text
countdown = "count :: Int -> Int\ncount n = case n > 0 of { True -> count (n - 1); False -> 0 }\n"

-- | an operator of the program between values that no primitive takes, and one that is bound inside a definition.
otherOperands :: [(String, Text)]
otherOperands =
    [ ("an operator on a datatype", "data Nat = Zero | Succ Nat\n\n(-) :: Nat -> Nat -> Nat\n(-) a b = a\n\nsame :: Id Nat (Succ Zero - Zero) (Succ Zero)\nsame = Refl\n")
    , ("an operator with operands of two types", "data Nat = Zero | Succ Nat\n\n(+) :: Int -> Nat -> Int\n(+) a b = a\n\nsame :: Id Int (5 + Zero) 5\nsame = Refl\n")
    , ("an operator of a where block", standardTypes <> "five :: Int -> Int\nfive x = x - 3\n  where\n    (-) :: Int -> Int -> Int\n    (-) a b = 77\n\nsame :: Id Int (five 5) 77\nsame = Refl\n")
    ]

-- | a prefix minus where the program has a class for it.
negations :: [(String, Text)]
negations =
    [ ("a class of negations without integers", "data Sign = Plus | Minus\n\nclass Neg a where\n    negate :: a -> a\n\ninstance Neg Sign where\n    negate = \\s -> Minus\n\nsame :: Id Sign (- Plus) Minus\nsame = Refl\n\nnumber :: Id Int (- 3) (primIntNeg 3)\nnumber = Refl\n")
    , ("a negation of integers that is primitive", "class Neg a where\n    negate :: a -> a\n\ninstance Neg Int where\n    negate = \\n -> primIntNeg n\n\nsame :: Id Int (- 3) (negate 3)\nsame = Refl\n")
    ]

-- | recursion that only the names of the operators make look smaller, and a negation that a prefix minus would not mean.
refusedPrograms :: [(String, Text, Text)]
refusedPrograms =
    [ ("recursion with a minus that adds", standardTypes <> "(-) :: Int -> Int -> Int\n(-) a b = primIntAdd a b\n\n" <> countdown, "Non-terminating")
    , ("recursion with a comparison the other way", standardTypes <> "(>) :: Int -> Int -> Bool\n(>) a b = primIntLt a b\n\n" <> countdown, "Non-terminating")
    , ("recursion with a minus with exchanged operands", standardTypes <> "(-) :: Int -> Int -> Int\n(-) a b = primIntSub b a\n\n" <> countdown, "Non-terminating")
    , ("another negation of integers", "class Neg a where\n    negate :: a -> a\n\ninstance Neg Int where\n    negate = \\n -> 77\n", "prefix minus")
    , ("an operator at a type without an instance", standardTypes <> "class Meaning a where\n    (-) :: a -> a -> a\n\nfive :: Int\nfive = 5 - 3\n", "No instance found")
    ]
