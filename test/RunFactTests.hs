{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-25

{- | a run is about the definitions of the module and never about what a branch assumes.

in a branch of a match the checker reads the matched value as the constructor of the branch. a run that
believes this about a global finds a value that the global does not have, and the recorded fact holds for
the whole module, so a proof of it can leave the dead branch. the elaborator has to run with the real
definitions, and the core has to repeat every recorded run in the finished module and not believe the record.
-}
module RunFactTests (testRunFacts) where

import AST (Expression (..), Identifier (..), Visibility (..))
import Core.Gate (verifyCoreContext, verifyExpression, verifyModuleContext)
import Data.Either (isLeft)
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import qualified Data.Text as Text
import ProbeSupport (assertProbes, checkText)
import Support (assert)
import TypeChecker (Context (..), synthesize)

-- | the programs through the elaborator, then recorded facts through the core alone.
testRunFacts :: Context -> IO ()
testRunFacts preludeContext = do
    assertProbes preludeContext acceptedPrograms refusedPrograms
    testForgedFacts preludeContext
    testExpressions preludeContext

-- | a flag that is false, and a way to take a proof about it out of the branch in which it was made.
carrier :: Text
carrier =
    Text.unlines
        [ "flag :: Bool"
        , "flag = False"
        , ""
        , "data Wrap (b :: Bool) :: Id Bool b True -> Type where"
        , "    MkWrap :: (p :: Id Bool b True) -> Wrap b p"
        , ""
        , "same :: {b :: Bool} -> {p :: Id Bool b True} -> Wrap b p -> Wrap b p -> Nat"
        , "same _ _ = Zero"
        , ""
        , "taken :: (b :: Bool) -> {p :: Id Bool b True} -> (Wrap b p -> Nat) -> Id Bool b True"
        , "taken b f = p"
        , ""
        ]

-- | runs in a branch that do not lean on the branch.
acceptedPrograms :: [(String, Text)]
acceptedPrograms =
    [ ("a true run in a branch on a global", carrier <> "ok :: Id Bool (not flag) True\nok = case flag as b return Id Bool (not flag) True of { True -> byRun (not flag); False -> byRun (not flag) }\n")
    , ("a true run in a branch on a parameter", carrier <> "ok :: Bool -> Id Bool (not flag) True\nok b = case b of { True -> byRun (not flag); False -> byRun (not flag) }\n")
    , ("the result type of a match on a global", carrier <> "ok :: Id Bool (not (not flag)) flag\nok = case flag as b return Id Bool (not (not b)) b of { True -> Refl; False -> Refl }\n")
    , ("a match on a global that uses the constructor", carrier <> "ok :: Nat\nok = case flag of { True -> Zero; False -> Succ Zero }\n\nvalue :: Id Nat ok (Succ Zero)\nvalue = Refl\n")
    , ("a true run about a partial constant", "partial coin :: Bool\ncoin = True\n\nyes :: Id Bool coin True\nyes = byRun coin\n")
    , ("a true run about an instance", "class Has a where\n    has :: a -> Bool\n\ninstance Has Nat where\n    has n = True\n\nyes :: Id Bool (has Zero) True\nyes = byRun (has Zero)\n")
    ]

-- | runs that are true only in the branch, on every kind of global value.
refusedPrograms :: [(String, Text, Text)]
refusedPrograms =
    [ ("a run on the matched global", carrier <> leaves "flag" "flag" "True" "flag", isFalse)
    , ("a run on a definition over the matched global", carrier <> "other :: Bool\nother = not (not flag)\n\n" <> leaves "other" "flag" "True" "other", isFalse)
    , ("a run on a matched partial constant", carrier <> "partial coin :: Bool\ncoin = False\n\n" <> leaves "coin" "coin" "True" "coin", isFalse)
    , ("two runs on one partial constant", carrier <> "partial coin :: Bool\ncoin = True\n\nyes :: Id Bool coin True\nyes = byRun coin\n\n" <> leaves "(not coin)" "coin" "False" "(not coin)", isFalse)
    , ("a run on a matched number", carrier <> "count :: Nat\ncount = Zero\n\nabove :: Nat -> Bool\nabove Zero = False\nabove (Succ n) = True\n\n" <> leavesNat "(above count)" "count", isFalse)
    , ("a run on a class method of an instance", carrier <> "class Has a where\n    has :: a\n\ninstance Has Bool where\n    has = False\n\nheld :: Bool\nheld = has\n\n" <> leaves "held" "held" "True" "held", isFalse)
    , ("a run on a mutual definition", carrier <> "evenly :: Nat -> Bool\noddly :: Nat -> Bool\nevenly Zero = True\nevenly (Succ n) = oddly n\noddly Zero = False\noddly (Succ n) = evenly n\n\nzeroOdd :: Bool\nzeroOdd = oddly Zero\n\n" <> leaves "zeroOdd" "zeroOdd" "True" "zeroOdd", isFalse)
    , ("a run on a local name for a global", carrier <> "bad :: Id Bool flag True\nbad = let b = flag in case b of { True -> byRun b; False -> byRun flag }\n", "is not closed")
    , ("a run on a matched parameter", carrier <> "bad :: (b :: Bool) -> Nat\nbad b = case b of { True -> same (MkWrap {b} (byRun b)) (MkWrap (byRun b)); False -> Zero }\n", "is not closed")
    , ("a proof by computation about the matched global", carrier <> "bad :: Id Bool flag True\nbad = taken flag (\\w -> case flag as b return Nat of { True -> same w (MkWrap (Refl Bool flag)); False -> Zero })\n", "Type mismatch")
    ]
  where
    isFalse = "did not evaluate to True"
    leaves statement matched branch run =
        "bad :: Id Bool " <> statement <> " True\nbad = taken " <> statement <> " (\\w -> case " <> matched <> " as b return Nat of { " <> branch <> " -> same w (MkWrap (byRun " <> run <> ")); _ -> Zero })\n"
    leavesNat statement matched =
        "bad :: Id Bool " <> statement <> " True\nbad = taken " <> statement <> " (\\w -> case " <> matched <> " as b return Nat of { Succ n -> same w (MkWrap (byRun " <> statement <> ")); _ -> Zero })\n"

{- | facts that nobody ran, put into a checked module with a definition that uses them.
the elaborator takes no part, so the refusal is that of the core.
-}
testForgedFacts :: Context -> IO ()
testForgedFacts preludeContext = do
    checked <- checkText "the module of the facts" preludeContext (carrier <> "partial coin :: Bool\ncoin = True\n\npartial ghost :: Bool\nghost = ghost\n")
    let recorded statement = checked{contextRunFacts = [(Identifier "_byRun_0", statement, 0)]}
        used statement = store "fact" (truth statement) (ByRun statement) (recorded statement)
        answers context = (verifyCoreContext context, verifyModuleContext [] context)
        accepts label context = assert (answers context == (Right (), Right ())) (label ++ ": the core refuses it: " ++ show (answers context))
        refuses label context = assert (isLeft (fst (answers context)) && isLeft (snd (answers context))) (label ++ ": the core believes it")
    accepts "a true fact" (used (negation (global "flag")))
    accepts "a true fact about a partial constant" (used (global "coin"))
    refuses "a false fact" (used (global "flag"))
    refuses "a false fact that no definition uses" (recorded (global "flag"))
    refuses "a false fact about a partial constant" (used (negation (global "coin")))
    refuses "a fact about a run without an end" (used (global "ghost"))
    refuses "a fact about a variable" (recorded (global "nobody"))
    refuses "a fact about a value of another type" (recorded (global "Zero"))
    refuses "a use of a fact that is stated about another term" (store "fact" (truth (global "flag")) (ByRun (global "flag")) (recorded (negation (global "flag"))))
  where
    global = Variable . Identifier
    negation = Application Explicit (global "not")
    truth statement = foldl (Application Explicit) Identity [global "Bool", statement, global "True"]
    store name statement value context =
        context
            { contextTypes = Map.insert (Identifier name) statement (contextTypes context)
            , contextValues = Map.insert (Identifier name) value (contextValues context)
            }

-- | an expression at the prompt with a run in it: the run is repeated for it too.
testExpressions :: Context -> IO ()
testExpressions preludeContext = do
    checked <- checkText "the module of the prompt" preludeContext carrier
    let trueRun = ByRun (Application Explicit (Variable (Identifier "not")) (Variable (Identifier "flag")))
        falseRun = ByRun (Variable (Identifier "flag"))
        statement = foldl (Application Explicit) Identity [Variable (Identifier "Bool"), Variable (Identifier "flag"), Variable (Identifier "True")]
    case synthesize checked trueRun of
        Right (elaborated, inferred, _) -> assert (verifyExpression [] checked elaborated inferred == Right ()) ("a true run at the prompt is refused: " ++ show (verifyExpression [] checked elaborated inferred))
        Left diagnostic -> assert False ("a true run at the prompt: " ++ show diagnostic)
    assert (isLeft (verifyExpression [] checked{contextRunFacts = [(Identifier "_byRun_0", Variable (Identifier "flag"), 0)]} falseRun statement)) "a false run at the prompt is believed"
