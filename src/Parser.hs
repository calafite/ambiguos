{-# LANGUAGE OverloadedStrings #-}

module Parser
    ( ParseError (..)
    , FixityEnv
    , defaultFixityEnv
    , fixityOf
    , parseExpression
    , parseExpressionWith
    , parseStatement
    , parseStatementWith
    , parseProgram
    , parseProgramWith
    , groupStatements
    , renderParseError
    , renderParseErrorWithSource
    ) where

import AST (Expression (..), Fixity (..), Statement (..))
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import Lexer (PosToken (..), tokenize)
import Layout (insertLayout)
import Parser.Decl (groupStatements, statementParser)
import Parser.Error (renderParseError, renderParseErrorWithSource)
import Parser.Expr (expressionParser)
import Parser.Monad (FixityEnv, ParseError (..), Parser (..), defaultFixityEnv, fixityOf)
import Parser.Normalize (normalizePatterns, normalizeStatement)

runCompleteParser :: Parser a -> [PosToken] -> Either ParseError a
runCompleteParser parser tokens =
    case runParser parser tokens of
        Right (result, []) -> Right result
        Right (_, PosToken pos unconsumed : _) -> Left (UnexpectedToken unconsumed pos)
        Left err -> Left err

parseExpression :: Text -> Either ParseError Expression
parseExpression = parseExpressionWith defaultFixityEnv

parseExpressionWith :: FixityEnv -> Text -> Either ParseError Expression
parseExpressionWith env input = do
    tokens <- case tokenize input of
        Left lexErr -> Left (ErrorLexical lexErr)
        Right toks -> Right (insertLayout toks)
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
    tokens <- case tokenize input of
        Left lexErr -> Left (ErrorLexical lexErr)
        Right toks -> Right (insertLayout toks)
    stmts <- groupStatements <$> parseAll env tokens
    pure (map normalizeStatement stmts)
  where
    parseAll :: FixityEnv -> [PosToken] -> Either ParseError [Statement]
    parseAll _ [] = Right []
    parseAll e toks@(PosToken pos t : _) = do
        (stmt, rest) <- runParser (statementParser e) toks
        if length rest == length toks
            then Left (UnexpectedToken t pos)
            else case stmt of
                FixityDeclaration assoc prec ops ->
                    let e' = foldr (\op ex -> Map.insert op (Fixity assoc prec) ex) e ops
                     in (stmt :) <$> parseAll e' rest
                _ -> (stmt :) <$> parseAll e rest
