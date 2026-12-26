-- author: Walter Linhares
-- created: 2026-11-29
-- modified: 2026-12-25

module Support (
    assert,
    assertType,
    orFail,
    parseOrDie,
    loadOrDie,
    evalOrDie,
    defineOrDie,
    unwrap,
    floatLiteral,
    stripExpressionLocations,
    stripStatementLocations
  ) where

import AST (CaseBranch (..), Clause (..), Expression (..), Guard (..), GuardedRhs (..), Identifier (..), Literal (..), RecordField (..), Statement (..), Visibility (..))
import Data.Text (Text)
import qualified Data.Text as Text
import Evaluation (Value, evaluate)
import FloatLiteral (floatFromNumber)
import qualified Module
import Parser (parseExpression, parseExpressionWith, parseProgramWith)
import Pretty (prettyExpression)
import System.Exit (exitFailure)
import TypeChecker (Context (..), checkStatements, lookupContext, synthesize)

assert :: Bool -> String -> IO ()
assert True _ = pure ()
assert False msg = putStrLn ("FAIL: " ++ msg) >> exitFailure

-- | the float literal with the value of a number.
floatLiteral :: Double -> Literal
floatLiteral = LitFloat . floatFromNumber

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
    expression <- orFail ("parse error in " ++ Text.unpack source) (parseExpressionWith (contextFixities context) source)
    (elaborated, _, _) <- orFail ("type error in " ++ Text.unpack source) (synthesize context expression)
    pure (evaluate (contextRuntimeEnv context) elaborated)

defineOrDie :: Context -> Text -> IO Context
defineOrDie context source = do
    statements <- orFail "definition parse" (parseProgramWith (contextFixities context) source)
    (updated, _, goals) <- orFail "definition typecheck" (checkStatements context statements)
    assert (null goals) ("inference left goals for " ++ Text.unpack source)
    pure updated

unwrap :: Expression -> Expression
unwrap (Located _ e) = unwrap e
unwrap e = e

-- | An expression without its source locations. The parser names the binders
-- of constraints (@C a => t@) after their position, so they are renamed to
-- one name; nothing can refer to them.
stripExpressionLocations :: Expression -> Expression
stripExpressionLocations expression = case expression of
    Located _ inner -> strip inner
    Lambda visibility name parameterType body -> Lambda visibility name (fmap strip parameterType) (strip body)
    Application visibility function argument -> Application visibility (strip function) (strip argument)
    Pi Instance (Identifier name) domain codomain
        | Text.isPrefixOf (Text.pack "_instance") name -> Pi Instance (Identifier (Text.pack "_instance")) (strip domain) (strip codomain)
    Pi visibility name domain codomain -> Pi visibility name (strip domain) (strip codomain)
    Let name definitionType definition body -> Let name (fmap strip definitionType) (strip definition) (strip body)
    Case scrutinee motive branches -> Case (strip scrutinee) (fmap (fmap strip) motive) (map stripCaseBranch branches)
    Annotation term annotationType -> Annotation (strip term) (strip annotationType)
    ByRun inner -> ByRun (strip inner)
    Projection term field -> Projection (strip term) field
    RecordLiteral name fields -> RecordLiteral name [(field, strip value) | (field, value) <- fields]
    Tuple elements -> Tuple (map strip elements)
    _ -> expression
  where
    strip = stripExpressionLocations

stripCaseBranch :: CaseBranch -> CaseBranch
stripCaseBranch (CaseBranch pattern rhss wheres) =
    CaseBranch pattern (map stripGuardedRhs rhss) (map stripStatementLocations wheres)

stripGuardedRhs :: GuardedRhs -> GuardedRhs
stripGuardedRhs (GuardedRhs guards body) = GuardedRhs (map stripGuard guards) (stripExpressionLocations body)
  where
    stripGuard (BoolGuard condition) = BoolGuard (stripExpressionLocations condition)
    stripGuard (PatGuard pattern scrutinee) = PatGuard pattern (stripExpressionLocations scrutinee)

stripClause :: Clause -> Clause
stripClause (Clause name patterns rhss wheres) =
    Clause name patterns (map stripGuardedRhs rhss) (map stripStatementLocations wheres)

-- | A statement without the source locations of its expressions.
stripStatementLocations :: Statement -> Statement
stripStatementLocations statement = case statement of
    TypeSignature name ty -> TypeSignature name (strip ty)
    Definition partial name ty body -> Definition partial name (fmap strip ty) (strip body)
    FunctionClause clause -> FunctionClause (stripClause clause)
    FunctionDefinition partial name ty clauses -> FunctionDefinition partial name (fmap strip ty) (map stripClause clauses)
    Evaluation expression -> Evaluation (strip expression)
    DataDeclaration name params universe constructors derived ->
        DataDeclaration name (map stripParameter params) (strip universe) [(constructor, strip ty) | (constructor, ty) <- constructors] derived
    TypeAlias name params body -> TypeAlias name (map stripParameter params) (strip body)
    RecordDeclaration name params universe fields constructor derived ->
        RecordDeclaration name (map stripParameter params) (strip universe) (map stripField fields) constructor derived
    ClassDeclaration name superclasses params universe fields methods ->
        ClassDeclaration name (map strip superclasses) [(visibility, param, fmap strip ty) | (visibility, param, ty) <- params]
            (strip universe) (map stripField fields) [(method, map stripClause clauses) | (method, clauses) <- methods]
    InstanceDeclaration name params headType methods ->
        InstanceDeclaration name (map stripParameter params) (strip headType) [(method, map stripClause clauses) | (method, clauses) <- methods]
    FixityDeclaration {} -> statement
    ModuleHeader {} -> statement
    ImportStmt {} -> statement
  where
    strip = stripExpressionLocations
    stripParameter (visibility, name, ty) = (visibility, name, strip ty)
    stripField (RecordField name ty) = RecordField name (strip ty)
