{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-11-16
-- modified: 2026-12-25

module Parser.Pattern
    ( parseCasePattern
    , parseOperandPattern
    ) where

import AST (Identifier (..), Literal (..), Pattern (..))
import Control.Applicative (Alternative (..), many, optional)
import Data.Char (isUpper)
import qualified Data.Text as Text
import FloatLiteral (floatFromNumber)
import Lexer (PosToken (..), Token (..), isConstructorOperator)
import Parser.Monad (Parser, consumeToken, expectToken, parseIdentifier, parseParenOp, peekPosToken, peekToken, separatedBy)

parseCasePattern :: Parser Pattern
parseCasePattern = do
    mAs <- optional (do
        name <- parseIdentifier
        expectToken TokenAt "'@'"
        pure name)
    left <- parsePatternAtom
    mNext <- peekToken
    -- An infix constructor operator (@:@, @:>@, ...). Patterns are parsed
    -- without fixities, so a chain of them nests to the right, like @:@.
    case mNext >>= constructorOperator of
        Just op -> do
            _ <- consumeToken
            right <- parseCasePattern
            pure (asPattern mAs (PatCon op [left, right]))
        Nothing -> pure (asPattern mAs left)
  where
    constructorOperator token = case token of
        TokenColon -> Just (Identifier ":")
        TokenOperator op | isConstructorOperator op -> Just op
        _ -> Nothing
    asPattern Nothing pat = pat
    asPattern (Just name) pat = PatAs name pat

-- | An operand of an infix operator in a pattern position: a pattern
-- without infix constructor operators, such as @x@, @Just x@, @n\@(Succ m)@
-- or a parenthesised pattern.
parseOperandPattern :: Parser Pattern
parseOperandPattern = do
    mAs <- optional (do
        name <- parseIdentifier
        expectToken TokenAt "'@'"
        pure name)
    atom <- parsePatternAtom
    pure (maybe atom (`PatAs` atom) mAs)

parsePatternAtom :: Parser Pattern
parsePatternAtom =
    parseListPattern
        <|> parseNegativePattern
        <|> do
            mPt <- peekPosToken
            case mPt of
                Just (PosToken _ (TokenNatural n)) -> consumeToken *> pure (PatLit (LitInt (fromInteger n)))
                Just (PosToken _ (TokenFloat n)) -> consumeToken *> pure (PatLit (LitFloat (floatFromNumber n)))
                Just (PosToken _ (TokenChar c)) -> consumeToken *> pure (PatLit (LitChar c))
                Just (PosToken _ (TokenString s)) -> consumeToken *> pure (PatLit (LitString s))
                Just (PosToken _ TokenUnderscore) -> consumeToken *> pure PatWild
                Just (PosToken _ (TokenHole Nothing)) -> consumeToken *> pure PatWild
                Just (PosToken _ TokenKeywordRefl) ->
                    consumeToken *> (PatCon (Identifier "Refl") <$> many parsePatternArgument)
                Just (PosToken _ (TokenIdentifier name)) -> do
                    _ <- consumeToken
                    if constructorName name
                        then PatCon name <$> many parsePatternArgument
                        else pure (PatVar name)
                Just (PosToken _ TokenLeftParen) -> parsePrefixOperatorPattern <|> parseTupleOrParenPattern
                _ -> empty

-- | A constructor operator applied prefix, as in @(:>) x xs@.
parsePrefixOperatorPattern :: Parser Pattern
parsePrefixOperatorPattern = do
    op <- parseParenOp
    if isConstructorOperator op
        then PatCon op <$> many parsePatternArgument
        else empty

parseNegativePattern :: Parser Pattern
parseNegativePattern = do
    expectToken (TokenOperator (Identifier "-")) "'-'"
    mPt <- peekPosToken
    case mPt of
        Just (PosToken _ (TokenNatural n)) ->
            consumeToken *> pure (PatLit (LitInt (negate (fromInteger n))))
        Just (PosToken _ (TokenFloat n)) ->
            consumeToken *> pure (PatLit (LitFloat (floatFromNumber (negate n))))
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

{- | parses one argument of a constructor pattern.
a constructor in this place stands alone, and one with arguments needs parentheses, so that a pair of
zero and a variable has two arguments.
-}
parsePatternArgument :: Parser Pattern
parsePatternArgument = do
    next <- peekToken
    case next of
        Just TokenKeywordRefl -> consumeToken *> pure (PatCon (Identifier "Refl") [])
        Just (TokenIdentifier name) | constructorName name -> consumeToken *> pure (PatCon name [])
        _ -> parsePatternAtom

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
