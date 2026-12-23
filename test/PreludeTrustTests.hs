{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-23
module PreludeTrustTests (testPreludeTrust) where

import qualified Control.Exception as Exception
import Control.Monad (forM_, unless)
import Data.Text (Text)
import qualified Data.Text as Text
import qualified Data.Text.IO as TextIO
import qualified Module
import System.Directory (createDirectoryIfMissing, getTemporaryDirectory, removePathForcibly)
import System.Exit (exitFailure)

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

{- | the proposition gate sends a program to the core when it mentions the
proposition sort, and the core cannot lower every construct. the standard
prelude mentions propositions in the type of its decisions, so a program that only
imports it must not be sent there, while a program or library that brings
propositions of its own still must.
-}
testPreludeTrust :: IO ()
testPreludeTrust = do
    failures <- concat <$> traverse checkScenario scenarios
    forM_ failures (putStrLn . ("FAIL: prelude trust: " ++))
    unless (null failures) exitFailure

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

-- | a program the core cannot lower, because it matches a nested pattern.
nestedProgram :: [Text]
nestedProgram =
    [ "nested :: Maybe Nat -> Nat"
    , "nested m = case m of { Just (Succ k) -> k; _ -> Zero }"
    ]

-- | the scenarios: the trusted name, any other name, and a program with its own proposition.
scenarios :: [Scenario]
scenarios =
    [ Scenario
        "a program that only imports the standard prelude"
        [("prelude.amb", propositionLibrary), ("main.amb", "import prelude" : "" : nestedProgram)]
        Loads
    , Scenario
        "a library of another name that mentions propositions"
        [("lib.amb", propositionLibrary), ("main.amb", "import lib" : "" : nestedProgram)]
        RefusedByCore
    , Scenario
        "a program that mentions propositions beside the standard prelude"
        [ ("prelude.amb", propositionLibrary)
        , ("main.amb", "import prelude" : "" : "data Own :: Prop where" : "    MkOwn :: Own" : "" : nestedProgram)
        ]
        RefusedByCore
    , Scenario
        "a program that imports the standard prelude qualified"
        [("prelude.amb", propositionLibrary), ("main.amb", "import qualified prelude as P" : "import prelude" : "" : nestedProgram)]
        Loads
    ]

-- | writes a scenario into a fresh directory, loads its entry module and judges the result.
checkScenario :: Scenario -> IO [String]
checkScenario scenario = do
    result <- withScenarioDirectory $ \directory -> do
        forM_ (scenarioFiles scenario) $ \(name, contents) ->
            TextIO.writeFile (directory ++ "/" ++ name) (Text.unlines contents)
        Module.loadModule (directory ++ "/main.amb")
    pure $ case (scenarioVerdict scenario, result) of
        (Loads, Right _) -> []
        (Loads, Left err) -> [scenarioLabel scenario ++ ": expected a clean load, got " ++ show err]
        (RefusedByCore, Left (Module.ModuleCoreValidationError _ _)) -> []
        (RefusedByCore, Left err) -> [scenarioLabel scenario ++ ": expected the core to refuse, got " ++ show err]
        (RefusedByCore, Right _) -> [scenarioLabel scenario ++ ": expected the core to refuse, got a clean load"]

-- | creates a clean scratch directory and always removes it.
withScenarioDirectory :: (FilePath -> IO a) -> IO a
withScenarioDirectory action = do
    temporary <- getTemporaryDirectory
    let directory = temporary ++ "/ambiguos-prelude-trust"
    Exception.bracket
        (removePathForcibly directory >> createDirectoryIfMissing True directory >> pure directory)
        removePathForcibly
        action
