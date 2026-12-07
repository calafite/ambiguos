{-# LANGUAGE OverloadedStrings #-}

module Parser
    ( ParseError (..)
    , FixityEnv
    , defaultFixityEnv
    , fixityOf
    , negationOperation
    , parseExpression
    , parseExpressionWith
    , parseStatement
    , parseStatementWith
    , parseProgram
    , parseProgramWith
    , parseImportsWith
    , groupStatements
    , renderParseError
    , renderParseErrorWithSource
    ) where

import AST (Expression (..), Fixity (..), Statement (..))
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import Lexer (PosToken (..), tokenizeWithEnd)
import Layout (insertLayout)
import Parser.Decl (groupStatements, statementParser)
import Parser.Error (renderParseError, renderParseErrorWithSource)
import Parser.Expr (expressionParser, negationOperation)
import Parser.Monad (FixityEnv, ParseError (..), Parser, continuesStatement, defaultFixityEnv, fixityOf, runParser, unexpectedToken)
import Parser.Normalize (normalizePatterns, normalizeStatement)

runCompleteParser :: Parser a -> [PosToken] -> Either ParseError a
runCompleteParser parser tokens =
    case runParser parser tokens of
        Right (result, []) -> Right result
        Right (_, unconsumed : _) -> Left (unexpectedToken unconsumed)
        Left err -> Left (locateEndOfInput tokens err)

-- | Give a running-out-of-input error the position of the last token, so it
-- is reported on the line where the input ends.
locateEndOfInput :: [PosToken] -> ParseError -> ParseError
locateEndOfInput tokens err = case (err, tokens) of
    (UnexpectedEndOfInput Nothing, _ : _) -> UnexpectedEndOfInput (Just (tokenPos (last tokens)))
    _ -> err

parseExpression :: Text -> Either ParseError Expression
parseExpression = parseExpressionWith defaultFixityEnv

parseExpressionWith :: FixityEnv -> Text -> Either ParseError Expression
parseExpressionWith env input = do
    tokens <- case tokenizeWithEnd input of
        Left lexErr -> Left (ErrorLexical lexErr)
        Right (toks, end) -> Right (insertLayout end toks)
    expr <- runCompleteParser (expressionParser env) tokens
    pure (normalizePatterns expr)

parseStatement :: Text -> Either ParseError Statement
parseStatement = parseStatementWith defaultFixityEnv

parseStatementWith :: FixityEnv -> Text -> Either ParseError Statement
parseStatementWith env input = do
    statements <- parseProgramWith env input
    case statements of
        [statement] -> Right statement
        _ -> Left (UnexpectedEndOfInput Nothing)

parseProgram :: Text -> Either ParseError [Statement]
parseProgram = parseProgramWith defaultFixityEnv

parseProgramWith :: FixityEnv -> Text -> Either ParseError [Statement]
parseProgramWith env input = do
    tokens <- tokenizeProgram input
    case parseStatements env tokens of
        (stmts, Nothing) -> Right (map normalizeStatement (groupStatements stmts))
        (_, Just err) -> Left (locateEndOfInput tokens err)

-- | The import statements of a program, in source order. Import syntax does
-- not depend on operator fixities, so a module loader can read its imports
-- (and so learn their fixities) before parsing the whole program. Statements
-- after the first syntax error are not inspected.
parseImportsWith :: FixityEnv -> Text -> [Statement]
parseImportsWith env input = case tokenizeProgram input of
    Left _ -> []
    Right tokens -> [stmt | stmt@ImportStmt{} <- fst (parseStatements env tokens)]

tokenizeProgram :: Text -> Either ParseError [PosToken]
tokenizeProgram input = case tokenizeWithEnd input of
    Left lexErr -> Left (ErrorLexical lexErr)
    Right (toks, end) -> Right (insertLayout end toks)

-- | Parses statements one at a time, extending the fixity environment with
-- each fixity declaration, and returns the statements read before the
-- first error (if any).
parseStatements :: FixityEnv -> [PosToken] -> ([Statement], Maybe ParseError)
parseStatements _ [] = ([], Nothing)
parseStatements env toks@(firstToken : _) =
    case runParser (statementParser env) toks of
        Left err -> ([], Just err)
        Right (stmt, rest)
            | length rest == length toks -> ([], Just (unexpectedToken firstToken))
            -- A statement ends where its parser stops. A token after it that
            -- is indented still belongs to it (only a column-1 token starts
            -- a new statement), so it is an error rather than a statement.
            | leftover : _ <- rest
            , Right _ <- runParser continuesStatement rest ->
                ([stmt], Just (unexpectedToken leftover))
            | otherwise ->
                let env' = case stmt of
                        FixityDeclaration assoc prec ops ->
                            foldr (\op ex -> Map.insert op (Fixity assoc prec) ex) env ops
                        _ -> env
                    (stmts, err) = parseStatements env' rest
                 in (stmt : stmts, err)
