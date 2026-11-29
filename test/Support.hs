module Support (
    assert,
    assertType,
    orFail,
    parseOrDie,
    loadOrDie,
    evalOrDie,
    defineOrDie,
    unwrap
  ) where

import AST (Expression (..), Identifier (..))
import Data.Text (Text)
import qualified Data.Text as Text
import Evaluation (Value, evaluate)
import qualified Module
import Parser (parseExpression, parseProgram)
import Pretty (prettyExpression)
import System.Exit (exitFailure)
import TypeChecker (Context (..), checkStatement, lookupContext, synthesize)

assert :: Bool -> String -> IO ()
assert True _ = pure ()
assert False msg = putStrLn ("FAIL: " ++ msg) >> exitFailure

orFail :: Show failure => String -> Either failure result -> IO result
orFail label = either (\err -> putStrLn ("FAIL: " ++ label ++ ": " ++ show err) >> exitFailure) pure

assertType :: Context -> Text -> String -> IO ()
assertType context name expected = do
    inferredType <- orFail ("missing binding " ++ Text.unpack name) (lookupContext (Identifier name) context)
    let actual = Text.unpack (prettyExpression inferredType)
    assert (actual == expected) ("type of " ++ Text.unpack name ++ " was " ++ actual ++ ", expected " ++ expected)

parseOrDie :: Text -> IO Expression
parseOrDie source = orFail ("parse error in " ++ Text.unpack source) (parseExpression source)

loadOrDie :: FilePath -> IO Context
loadOrDie path = do
    result <- Module.loadModule path
    orFail ("module load " ++ path) result

evalOrDie :: Context -> Text -> IO Value
evalOrDie context source = do
    expression <- parseOrDie source
    (elaborated, _, _) <- orFail ("type error in " ++ Text.unpack source) (synthesize context expression)
    pure (evaluate (contextRuntimeEnv context) elaborated)

defineOrDie :: Context -> Text -> IO Context
defineOrDie context source = do
    statements <- orFail "definition parse" (parseProgram source)
    foldl define (pure context) statements
  where
    define ioContext statement = do
        current <- ioContext
        (updated, _, goals) <- orFail "definition typecheck" (checkStatement current statement)
        assert (null goals) ("inference left goals for " ++ Text.unpack source)
        pure updated

unwrap :: Expression -> Expression
unwrap (Located _ e) = unwrap e
unwrap e = e
