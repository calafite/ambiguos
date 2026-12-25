{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-25
module PreludeTrustTests (testPreludeTrust) where

import AST (Identifier (..))
import qualified Control.Exception as Exception
import Control.Monad (forM_, unless)
import Core.Gate (axiomUses, verifyExpression)
import Data.Either (isRight)
import Data.Text (Text)
import qualified Data.Text as Text
import qualified Data.Text.IO as TextIO
import qualified Module
import Parser (parseExpression)
import StandardPrelude (isStandardPrelude)
import Support (assert, orFail)
import System.Directory (createDirectoryIfMissing, getTemporaryDirectory, removePathForcibly)
import System.Exit (exitFailure)
import TypeChecker (Context (..), synthesize)

-- | what loading the entry module must do: succeed, or fail in the core gate.
data Verdict
    = Loads
    | RefusedByCore

-- | one set of module files, the entry module and the verdict it must get.
data Scenario = Scenario
    { scenarioLabel :: String
    , scenarioFiles :: [(FilePath, [Text])]
    , scenarioVerdict :: Verdict
    }

{- | the core cannot read every construct, and a program with one that it cannot read is refused, whatever
it imports and whether or not it mentions propositions. what the standard prelude is trusted for is
the meaning of its operators and the list of axioms, and that trust belongs to its text and not to the
name of its file.
-}
testPreludeTrust :: Context -> IO ()
testPreludeTrust preludeContext = do
    prelude <- TextIO.readFile "prelude.amb"
    testPreludeText prelude
    failures <- concat <$> traverse checkScenario (scenarios (Text.lines prelude))
    forM_ failures (putStrLn . ("FAIL: prelude trust: " ++))
    unless (null failures) exitFailure
    testHiddenAxiom (Text.lines prelude)
    testUnreadExpressions preludeContext

-- | only the exact text of the prelude is the standard prelude.
testPreludeText :: Text -> IO ()
testPreludeText prelude = do
    assert (isStandardPrelude prelude) "the prelude of the repository is not the one the checker was built with"
    assert (not (isStandardPrelude (prelude <> "\n"))) "a longer text is taken for the prelude"
    assert (not (isStandardPrelude (Text.unlines propositionLibrary))) "another library is taken for the prelude"

-- | a small library that mentions the proposition sort in a parameter kind.
propositionLibrary :: [Text]
propositionLibrary =
    [ "data Nat :: Type where"
    , "    Zero :: Nat"
    , "    Succ :: Nat -> Nat"
    , ""
    , "data Maybe (a :: Type) :: Type where"
    , "    Nothing :: Maybe a"
    , "    Just :: a -> Maybe a"
    , ""
    , "data Decide (p :: Prop) :: Type where"
    , "    Decide :: p -> Decide p"
    ]

-- | a library over the prelude with a proposition and a use of an axiom.
axiomLibrary :: [Text]
axiomLibrary =
    [ "data Any :: Prop where"
    , "    MkAny :: (a :: Type) -> a -> Any"
    , ""
    , "data Body = Stop | Go Any"
    , ""
    , "merge :: (p :: Prop) -> (q :: Prop) -> (p -> q) -> (q -> p) -> Id Prop p q"
    , "merge p q f g = propext {p} {q} f g"
    ]

-- | a program the core cannot lower, because only an induction refutes the equation it matches on.
unreadProgram :: [Text]
unreadProgram = unreadOver ""

-- | the same match in a function with one more parameter of the given type, written with its arrow.
unreadOver :: Text -> [Text]
unreadOver parameter =
    [ "noLoop :: " <> parameter <> "(n :: Nat) -> Id Nat n (Succ n) -> Nat"
    , "noLoop " <> (if Text.null parameter then "" else "_ ") <> "n p = case p of {}"
    ]

-- | the scenarios, given the lines of the real prelude.
scenarios :: [Text] -> [Scenario]
scenarios prelude =
    [ Scenario
        "a program that only imports the standard prelude"
        [("prelude.amb", prelude), ("main.amb", "import prelude" : "" : unreadProgram)]
        RefusedByCore
    , Scenario
        "a library of another name that mentions propositions"
        [("lib.amb", propositionLibrary), ("main.amb", "import lib" : "" : unreadProgram)]
        RefusedByCore
    , Scenario
        "a library that takes the name of the prelude"
        [("prelude.amb", propositionLibrary), ("main.amb", "import prelude" : "" : unreadProgram)]
        RefusedByCore
    , Scenario
        "a library that takes the name of the prelude in another directory"
        [("prelude.amb", prelude), ("other/prelude.amb", propositionLibrary), ("main.amb", "import other.prelude" : "" : unreadProgram)]
        RefusedByCore
    , Scenario
        "a program that mentions propositions beside the standard prelude"
        [ ("prelude.amb", prelude)
        , ("main.amb", "import prelude" : "" : "data Own :: Prop where" : "    MkOwn :: Own" : "" : unreadProgram)
        ]
        RefusedByCore
    , Scenario
        "a program that imports the standard prelude qualified"
        [("prelude.amb", prelude), ("main.amb", "import qualified prelude as P" : "import prelude" : "" : unreadProgram)]
        RefusedByCore
    , Scenario
        "a program over a decision of the prelude"
        [("prelude.amb", prelude), ("main.amb", "import prelude" : "" : unreadOver "Dec (Id Nat Zero Zero) -> ")]
        RefusedByCore
    , Scenario
        "a program over a decision of the prelude under a qualified name"
        [("prelude.amb", prelude), ("main.amb", "import qualified prelude as P" : "import prelude" : "" : unreadOver "P.Dec (Id Nat Zero Zero) -> ")]
        RefusedByCore
    , Scenario
        "a program that calls a decision of the prelude"
        [("prelude.amb", prelude), ("main.amb", "import prelude" : "" : "same = decEqNat Zero Zero" : "" : unreadProgram)]
        RefusedByCore
    , Scenario
        "a program with a minus of its own"
        [("main.amb", ownOperator "-" ++ operatorEquation "-")]
        Loads
    , Scenario
        "a program over a library with a minus of its own"
        [("lib.amb", ownOperator "-"), ("main.amb", "import lib" : "" : operatorEquation "-")]
        Loads
    , Scenario
        "a program over a library with a minus of its own and the name of the prelude"
        [("prelude.amb", ownOperator "-"), ("main.amb", "import prelude" : "" : operatorEquation "-")]
        Loads
    , Scenario
        "a program with a power of its own beside the standard prelude"
        [("prelude.amb", prelude), ("main.amb", "import prelude" : "" : ownOperator "^" ++ operatorEquation "^")]
        Loads
    ]

-- | an operator that is the same number for every two integers, which its primitive operation is not.
ownOperator :: Text -> [Text]
ownOperator name = ["(" <> name <> ") :: Int -> Int -> Int", "(" <> name <> ") a b = 77", ""]

-- | an equation that holds for that operator alone.
operatorEquation :: Text -> [Text]
operatorEquation name = ["same :: Id Int (5 " <> name <> " 3) 77", "same = Refl"]

-- | an axiom used by a library with the name of the prelude is in the footprint of a program that imports it.
testHiddenAxiom :: [Text] -> IO ()
testHiddenAxiom prelude = do
    loaded <- loadScenario [("prelude.amb", prelude), ("other/prelude.amb", "import lib" : "" : axiomLibrary), ("lib.amb", propositionLibrary), ("main.amb", ["import other.prelude"])]
    context <- orFail "the library that hides an axiom" loaded
    assert (axiomUses context == [("propext", [Identifier "merge"])]) ("the footprint of a program hides an axiom: " ++ show (axiomUses context))

-- | an expression with a form that the core cannot read is refused, whether or not it mentions propositions.
testUnreadExpressions :: Context -> IO ()
testUnreadExpressions preludeContext = do
    mapM_ readable ["Zero", "case decEqNat Zero Zero of { Yes _ -> Zero; No _ -> Zero }"]
    mapM_ unreadable [unread, "case decEqNat Zero Zero of { Yes _ -> " <> unread <> "; No _ -> Zero }"]
  where
    unread = "(\\(f :: (n :: Nat) -> Id Nat n (Succ n) -> Nat) -> Zero) (\\n p -> case p of {})"
    readable source = do
        verdict <- verified source
        assert (isRight verdict) ("an expression that the core reads is refused: " ++ show verdict)
    unreadable source = do
        verdict <- verified source
        assert (either (Text.isInfixOf "cannot read") (const False) verdict) ("an expression passes with a form that the core cannot read: " ++ show verdict)
    verified source = do
        expression <- orFail "an expression over the prelude" (parseExpression source)
        (elaborated, inferred, goals) <- orFail "an expression over the prelude" (synthesize preludeContext expression)
        pure (verifyExpression goals preludeContext elaborated inferred)

-- | writes a scenario into a fresh directory, loads its entry module and judges the result.
checkScenario :: Scenario -> IO [String]
checkScenario scenario = do
    result <- loadScenario (scenarioFiles scenario)
    pure $ case (scenarioVerdict scenario, result) of
        (Loads, Right _) -> []
        (Loads, Left err) -> [scenarioLabel scenario ++ ": expected a clean load, got " ++ show err]
        (RefusedByCore, Left (Module.ModuleCoreValidationError _ _)) -> []
        (RefusedByCore, Left err) -> [scenarioLabel scenario ++ ": expected the core to refuse, got " ++ show err]
        (RefusedByCore, Right _) -> [scenarioLabel scenario ++ ": expected the core to refuse, got a clean load"]

-- | writes module files into a clean scratch directory, which is always removed, and loads the entry module.
loadScenario :: [(FilePath, [Text])] -> IO (Either Module.ModuleError Context)
loadScenario files = withScenarioDirectory $ \directory -> do
    createDirectoryIfMissing True (directory ++ "/other")
    forM_ files $ \(name, contents) -> TextIO.writeFile (directory ++ "/" ++ name) (Text.unlines contents)
    Module.loadModule (directory ++ "/main.amb")

-- | creates a clean scratch directory and always removes it.
withScenarioDirectory :: (FilePath -> IO a) -> IO a
withScenarioDirectory action = do
    temporary <- getTemporaryDirectory
    let directory = temporary ++ "/ambiguos-prelude-trust"
    Exception.bracket
        (removePathForcibly directory >> createDirectoryIfMissing True directory >> pure directory)
        removePathForcibly
        action
