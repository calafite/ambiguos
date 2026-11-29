{-# LANGUAGE OverloadedStrings #-}

module Parser.Pattern
    ( parseCasePattern
    ) where

import AST (Identifier (..), Literal (..), Pattern (..))
import Control.Applicative (Alternative (..), many, optional)
import Data.Char (isUpper)
import qualified Data.Text as Text
import Lexer (PosToken (..), Token (..))
import Parser.Monad (Parser (..), consumeToken, expectToken, parseIdentifier, peekPosToken, peekToken, separatedBy)

parseCasePattern :: Parser Pattern
parseCasePattern = do
    mAs <- optional (do
        name <- parseIdentifier
        expectToken TokenAt "'@'"
        pure name)
    left <- parsePatternAtom
    mNext <- peekToken
    case mNext of
        Just TokenColon -> do
            _ <- consumeToken
            right <- parseCasePattern
            pure (asPattern mAs (PatCon (Identifier ":") [left, right]))
        _ -> pure (asPattern mAs left)
  where
    asPattern Nothing pat = pat
    asPattern (Just name) pat = PatAs name pat

parsePatternAtom :: Parser Pattern
parsePatternAtom =
    parseListPattern
        <|> parseNegativePattern
        <|> do
            mPt <- peekPosToken
            case mPt of
                Just (PosToken _ (TokenNatural n)) -> consumeToken *> pure (PatLit (LitInt (fromInteger n)))
                Just (PosToken _ (TokenFloat n)) -> consumeToken *> pure (PatLit (LitFloat n))
                Just (PosToken _ (TokenChar c)) -> consumeToken *> pure (PatLit (LitChar c))
                Just (PosToken _ (TokenString s)) -> consumeToken *> pure (PatLit (LitString s))
                Just (PosToken _ (TokenHole Nothing)) -> consumeToken *> pure PatWild
                Just (PosToken _ TokenKeywordRefl) ->
                    consumeToken *> (PatCon (Identifier "Refl") <$> many parsePatternArgument)
                Just (PosToken _ (TokenIdentifier name)) -> do
                    _ <- consumeToken
                    if constructorName name
                        then PatCon name <$> many parsePatternArgument
                        else pure (PatVar name)
                Just (PosToken _ TokenLeftParen) -> parseTupleOrParenPattern
                _ -> empty

parseNegativePattern :: Parser Pattern
parseNegativePattern = do
    expectToken (TokenOperator (Identifier "-")) "'-'"
    mPt <- peekPosToken
    case mPt of
        Just (PosToken _ (TokenNatural n)) ->
            consumeToken *> pure (PatLit (LitInt (negate (fromInteger n))))
        Just (PosToken _ (TokenFloat n)) ->
            consumeToken *> pure (PatLit (LitFloat (negate n)))
        _ -> empty

parseTupleOrParenPattern :: Parser Pattern
parseTupleOrParenPattern = do
    expectToken TokenLeftParen "'('"
    next <- peekToken
    case next of
        Just TokenRightParen -> consumeToken *> pure (PatTuple [])
        _ -> do
            first <- parseCasePattern
            mComma <- optional (expectToken TokenComma "','")
            case mComma of
                Just () -> do
                    remaining <- separatedBy parseCasePattern TokenComma "','"
                    expectToken TokenRightParen "')'"
                    pure (PatTuple (first : remaining))
                Nothing -> do
                    expectToken TokenRightParen "')'"
                    pure first

parsePatternArgument :: Parser Pattern
parsePatternArgument = parsePatternAtom

parseListPattern :: Parser Pattern
parseListPattern = do
    expectToken TokenLeftBracket "'['"
    nextTok <- peekToken
    case nextTok of
        Just TokenRightBracket -> consumeToken *> pure (PatList [])
        _ -> do
            patterns <- separatedBy parseCasePattern TokenComma "','"
            expectToken TokenRightBracket "']'"
            pure (PatList patterns)

constructorName :: Identifier -> Bool
constructorName (Identifier name) = case Text.uncons name of
    Just (c, _) -> isUpper c
    Nothing -> False
