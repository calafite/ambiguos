{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-25

{- | a program that the core cannot finish is refused, and a larger step budget only lets the core look longer.

the budget is a setting of the user, so it has to reach every module of a program, and it must not make a
false statement pass.
-}
module CoreBudgetTests (testCoreBudget) where

import AST (Expression (..), Identifier (..), Literal (..))
import qualified Control.Exception as Exception
import Core.Budget (takeBudget)
import Core.Gate (verifyModuleContext)
import Core.Syntax (defaultReductionBudget)
import Data.Either (isLeft)
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import qualified Data.Text as Text
import qualified Data.Text.IO as TextIO
import qualified Module
import ProbeSupport (checkText)
import Support (assert)
import System.Directory (createDirectoryIfMissing, getTemporaryDirectory, removePathForcibly)
import TypeChecker (Context (..), emptyContext)

-- | the option, the gate with and without it, and a program of two modules.
testCoreBudget :: Context -> IO ()
testCoreBudget preludeContext = do
    testOption
    testRaisedBudget preludeContext
    testImportedModule

-- | the option is taken from anywhere in a command, and a missing, a small or a repeated number is refused.
testOption :: IO ()
testOption = do
    assert (takeBudget ["check", "a.amb"] == Right (Nothing, ["check", "a.amb"])) "a command without the option changes"
    assert (takeBudget ["check", "--core-steps", "500000", "a.amb"] == Right (Just 500000, ["check", "a.amb"])) "the option before a file is not read"
    assert (takeBudget ["run", "a.amb", "--core-steps", "500000"] == Right (Just 500000, ["run", "a.amb"])) "the option at the end is not read"
    assert (takeBudget ["--core-steps", show defaultReductionBudget] == Right (Just defaultReductionBudget, [])) "the usual budget is refused"
    mapM_ (\arguments -> assert (isLeft (takeBudget arguments)) ("the option is accepted: " ++ unwords arguments)) misused
  where
    misused =
        [ ["check", "a.amb", "--core-steps"]
        , ["check", "--core-steps", "a.amb"]
        , ["check", "--core-steps", show (defaultReductionBudget - 1), "a.amb"]
        , ["check", "--core-steps", "-1", "a.amb"]
        , ["check", "--core-steps", "20000", "--core-steps", "30000", "a.amb"]
        ]

-- | a loop of the given number of rounds, and what the program says that it gives.
countDown :: Int -> Text -> Text
countDown rounds result =
    Text.unlines
        [ "countDown :: Int -> Int"
        , "countDown n = if n <= 0 then n else countDown (n - 1)"
        , ""
        , "ends :: Id Int (countDown " <> Text.pack (show rounds) <> ") " <> result
        , "ends = Refl"
        ]

-- | the statement passes with the budget that it needs, is refused with the usual one, and a false one is refused with both.
testRaisedBudget :: Context -> IO ()
testRaisedBudget preludeContext = do
    short <- checkText "a short loop" preludeContext (countDown 20 "0")
    long <- checkText "a long loop" preludeContext (countDown 2000 "0")
    assert (verifyModuleContext [] short == Right ()) ("a short loop is refused: " ++ show (verifyModuleContext [] short))
    assert (either (Text.isInfixOf "conversion step budget") (const False) (verifyModuleContext [] long)) ("a program that uses up the budget passes: " ++ show (verifyModuleContext [] long))
    assert (verifyModuleContext [] (raised long) == Right ()) ("the raised budget is not used: " ++ show (verifyModuleContext [] (raised long)))
    let false = long{contextTypes = Map.adjust endsAtOne (Identifier "ends") (contextTypes long)}
    assert (either (Text.isInfixOf "type mismatch") (const False) (verifyModuleContext [] (raised false))) ("a larger budget accepts a false statement: " ++ show (verifyModuleContext [] (raised false)))
    assert (isLeft (verifyModuleContext [] false)) "a false statement passes with the usual budget"
  where
    endsAtOne statement = case statement of
        Application visibility start _ -> Application visibility start (Literal (LitInt 1))
        _ -> statement

-- | the same context with a budget that is enough for the programs above.
raised :: Context -> Context
raised context = context{contextCoreBudget = Just 1000000}

-- | the budget reaches a module that is only imported.
testImportedModule :: IO ()
testImportedModule = do
    temporary <- getTemporaryDirectory
    let directory = temporary ++ "/ambiguos-core-budget"
        entry = directory ++ "/main.amb"
        accepted settings = either (const False) (const True) <$> Module.loadModuleWithGoals settings entry
    createDirectoryIfMissing True directory
    (usual, more) <- flip Exception.finally (removePathForcibly directory) $ do
        prelude <- TextIO.readFile "prelude.amb"
        TextIO.writeFile (directory ++ "/prelude.amb") prelude
        TextIO.writeFile (directory ++ "/long.amb") ("import prelude\n\n" <> countDown 2000 "0")
        TextIO.writeFile entry "import long\n\nagain :: Id Int (countDown 1500) 0\nagain = Refl\n"
        (,) <$> accepted emptyContext <*> accepted (raised emptyContext)
    assert (not usual) "an imported module that uses up the budget passes"
    assert more "the raised budget does not reach an imported module"
