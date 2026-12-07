{-# LANGUAGE OverloadedStrings #-}

module Parser.Monad
    ( FixityEnv
    , defaultFixityEnv
    , fixityOf
    , ParseError (..)
    , Parser
    , runParser
    , committed
    , parseFailure
    , expected
    , unexpectedToken
    , expectedAt
    , withTokenPrefix
    , withSpan
    , peekToken
    , peekPosToken
    , peekSecondToken
    , consumeToken
    , continuesStatement
    , expectToken
    , parseIdentifier
    , parseParenOp
    , braces
    , blockItems
    , blockItems1
    , separatedBy
    , optionalSemicolon
    ) where

import AST (Expression (..), Fixity (..), Identifier (..), Associativity (..))
import Control.Applicative (Alternative (..), many, optional)
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import Diagnostics (SourceSpan (..))
import Lexer (LexError (..), PosToken (..), SourcePos (..), Token (..), TokenOrigin (..))

type FixityEnv = Map.Map Identifier Fixity

-- | The fixities of the built-in operators, as in Haskell. @:@ is built-in
-- syntax (a fixity declaration cannot name it), so its @infixr 5@ lives here
-- rather than in the prelude: @1 : 2 : []@ is @1 : (2 : [])@ and
-- @x : xs ++ ys@ is @x : (xs ++ ys)@ in every module.
defaultFixityEnv :: FixityEnv
defaultFixityEnv = Map.fromList
    [ (Identifier ".", Fixity AssocRight 9)
    , (Identifier "^", Fixity AssocRight 8)
    , (Identifier "*", Fixity AssocLeft 7)
    , (Identifier "/", Fixity AssocLeft 7)
    , (Identifier "%", Fixity AssocLeft 7)
    , (Identifier "+", Fixity AssocLeft 6)
    , (Identifier "-", Fixity AssocLeft 6)
    , (Identifier "++", Fixity AssocRight 5)
    , (Identifier ":", Fixity AssocRight 5)
    , (Identifier "==", Fixity AssocNone 4)
    , (Identifier "/=", Fixity AssocNone 4)
    , (Identifier "<", Fixity AssocNone 4)
    , (Identifier "<=", Fixity AssocNone 4)
    , (Identifier ">", Fixity AssocNone 4)
    , (Identifier ">=", Fixity AssocNone 4)
    , (Identifier "&&", Fixity AssocRight 3)
    , (Identifier "||", Fixity AssocRight 2)
    , (Identifier "$", Fixity AssocRight 0)
    ]

fixityOf :: FixityEnv -> Identifier -> Fixity
fixityOf env op = Map.findWithDefault (Fixity AssocLeft 9) op env

data ParseError
    = ErrorLexical !LexError
    | UnexpectedEndOfInput !(Maybe SourcePos)
    | ExpectedToken !Text !Token !SourcePos
    | UnexpectedToken !Token !SourcePos
    -- | Like 'ExpectedToken', at a @{@, @;@ or @}@ that layout inserted.
    | ExpectedAtLayout !Text !Token !TokenOrigin !SourcePos
    -- | Like 'UnexpectedToken', at a @{@, @;@ or @}@ that layout inserted.
    | UnexpectedLayout !Token !TokenOrigin !SourcePos
    deriving (Eq, Show)

-- | The error for a token the parser cannot use here.
unexpectedToken :: PosToken -> ParseError
unexpectedToken (PosTokenFrom pos token origin) = case origin of
    Written -> UnexpectedToken token pos
    _ -> UnexpectedLayout token origin pos

-- | The error for a token found where the described construct was expected.
expectedAt :: Text -> PosToken -> ParseError
expectedAt description (PosTokenFrom pos token origin) = case origin of
    Written -> ExpectedToken description token pos
    _ -> ExpectedAtLayout description token origin pos

-- | The outcome of running a parser. A failure is either recoverable
-- ('Committed' 'False'): the alternatives of '<|>', 'optional' and 'many' may
-- still be tried; or committed ('Committed' 'True'): the parser had already
-- recognised its construct (see 'committed'), so the error is reported as is.
data Reply a
    = Parsed a [PosToken]
    | Failed !Committed ParseError

-- | Whether a failure happened inside a construct the parser had committed to.
type Committed = Bool

-- | A backtracking parser over layout-processed tokens, with explicit commit
-- points. Alternatives backtrack fully unless a failure is committed, and when
-- both alternatives fail recoverably the error that got furthest is kept.
newtype Parser a = Parser
    { stepParser :: [PosToken] -> Reply a
    }

-- | Run a parser, returning the result and the unconsumed tokens.
runParser :: Parser a -> [PosToken] -> Either ParseError (a, [PosToken])
runParser (Parser p) tokens = case p tokens of
    Parsed result remaining -> Right (result, remaining)
    Failed _ err -> Left err

instance Functor Parser where
    fmap f (Parser p) = Parser $ \tokens -> case p tokens of
        Parsed res remaining -> Parsed (f res) remaining
        Failed isCommitted err -> Failed isCommitted err

instance Applicative Parser where
    pure val = Parser $ \tokens -> Parsed val tokens
    Parser pf <*> Parser pa = Parser $ \tokens -> case pf tokens of
        Parsed f afterF -> case pa afterF of
            Parsed a afterA -> Parsed (f a) afterA
            Failed isCommitted err -> Failed isCommitted err
        Failed isCommitted err -> Failed isCommitted err

instance Alternative Parser where
    empty = Parser $ \tokens -> Failed False (unexpectedAt tokens)
    Parser p1 <|> Parser p2 = Parser $ \tokens ->
        case p1 tokens of
            Failed False firstErr -> case p2 tokens of
                Failed False secondErr -> Failed False (furthestError firstErr secondErr)
                reply -> reply
            reply -> reply

instance Monad Parser where
    Parser p >>= f = Parser $ \tokens -> case p tokens of
        Parsed val remaining -> stepParser (f val) remaining
        Failed isCommitted err -> Failed isCommitted err

-- | The error for a token the parser cannot use here.
unexpectedAt :: [PosToken] -> ParseError
unexpectedAt tokens = case tokens of
    (pt : _) -> unexpectedToken pt
    [] -> UnexpectedEndOfInput Nothing

-- | Longest-match error merging: of two failed alternatives, report the one
-- that got further into the input (the second on a tie, as it was tried last).
-- Running out of input counts as the furthest possible position.
furthestError :: ParseError -> ParseError -> ParseError
furthestError firstErr secondErr
    | errorReach firstErr > errorReach secondErr = firstErr
    | otherwise = secondErr
  where
    errorReach err = case err of
        ErrorLexical _ -> Nothing
        UnexpectedEndOfInput Nothing -> Just (SourcePos maxBound maxBound)
        UnexpectedEndOfInput (Just pos) -> Just pos
        ExpectedToken _ _ pos -> Just pos
        UnexpectedToken _ pos -> Just pos
        ExpectedAtLayout _ _ _ pos -> Just pos
        UnexpectedLayout _ _ pos -> Just pos

-- | Commit to a construct: a failure inside the given parser is no longer
-- recoverable, so enclosing '<|>', 'optional' and 'many' report it instead of
-- trying another reading of the same tokens. Use it right after the token (a
-- keyword, @=@, @|@, @<-@, ...) that identifies the construct unambiguously.
committed :: Parser a -> Parser a
committed (Parser p) = Parser $ \tokens -> case p tokens of
    Failed _ err -> Failed True err
    reply -> reply

-- | Fail at the current position with the given error, recoverably.
parseFailure :: ParseError -> Parser a
parseFailure err = Parser $ \_ -> Failed False err

-- | Fail with an 'ExpectedToken' error describing the current token.
expected :: Text -> Parser a
expected description = Parser $ \tokens -> Failed False $ case tokens of
    (pt : _) -> expectedAt description pt
    [] -> UnexpectedEndOfInput Nothing

-- | Run a parser on the prefix of the input chosen by the given function
-- (a logical line, say) and resume after the tokens it consumed. Running out
-- of the prefix is reported at the first token beyond it, where the restricted
-- construct ends, rather than as an end of input without a position.
withTokenPrefix :: ([PosToken] -> [PosToken]) -> Parser a -> Parser a
withTokenPrefix restrict (Parser p) = Parser $ \tokens ->
    let prefix = restrict tokens
        prefixLength = length prefix
     in case p prefix of
            Parsed result restPrefix -> Parsed result (drop (prefixLength - length restPrefix) tokens)
            Failed isCommitted (UnexpectedEndOfInput Nothing) -> case drop prefixLength tokens of
                (pt : _) -> Failed isCommitted (unexpectedToken pt)
                [] -> Failed isCommitted (UnexpectedEndOfInput Nothing)
            Failed isCommitted err -> Failed isCommitted err

withSpan :: Parser Expression -> Parser Expression
withSpan (Parser p) = Parser $ \tokens -> case tokens of
    [] -> p tokens
    (PosToken start _ : _) ->
        case p tokens of
            Parsed expr remaining ->
                let end = case remaining of
                        [] -> start
                        (PosToken pos _ : _) -> pos
                 in Parsed (Located (SourceSpan start end) expr) remaining
            result -> result

peekToken :: Parser (Maybe Token)
peekToken = Parser $ \tokens -> case tokens of
    [] -> Parsed Nothing []
    (PosToken _ t : _) -> Parsed (Just t) tokens

-- | The token after the next one, without consuming anything.
peekSecondToken :: Parser (Maybe Token)
peekSecondToken = Parser $ \tokens -> case tokens of
    _ : PosToken _ t : _ -> Parsed (Just t) tokens
    _ -> Parsed Nothing tokens

peekPosToken :: Parser (Maybe PosToken)
peekPosToken = Parser $ \tokens -> case tokens of
    [] -> Parsed Nothing []
    (pt : _) -> Parsed (Just pt) tokens

consumeToken :: Parser PosToken
consumeToken = Parser $ \tokens -> case tokens of
    [] -> Failed False (UnexpectedEndOfInput Nothing)
    (pt : ts) -> Parsed pt ts

-- | Succeed, consuming nothing, when the next token continues the current
-- top-level statement. Top level is not a layout block, so a token in column 1
-- always begins a new statement (the Haskell offside rule at top level).
continuesStatement :: Parser ()
continuesStatement = do
    mNext <- peekPosToken
    case mNext of
        Just (PosToken pos _) | posColumn pos > 1 -> pure ()
        _ -> empty

expectToken :: Token -> Text -> Parser ()
expectToken wanted description = do
    mNext <- peekPosToken
    case mNext of
        Just pt
            | tokenValue pt == wanted -> do
                _ <- consumeToken
                pure ()
            | otherwise -> parseFailure (expectedAt description pt)
        Nothing -> parseFailure (UnexpectedEndOfInput Nothing)

parseIdentifier :: Parser Identifier
parseIdentifier = parseNamed <|> parseParenOp
  where
    parseNamed = do
        mPt <- peekPosToken
        case mPt of
            Just (PosToken _ (TokenIdentifier ident)) -> consumeToken *> pure ident
            Just (PosToken _ (TokenOperator ident)) -> consumeToken *> pure ident
            Just (PosToken _ TokenUnderscore) -> consumeToken *> pure (Identifier "_")
            Just (PosToken _ (TokenHole Nothing)) -> consumeToken *> pure (Identifier "_")
            Just (PosToken _ (TokenHole (Just (Identifier name)))) ->
                consumeToken *> pure (Identifier ("_" <> name))
            _ -> empty

parseParenOp :: Parser Identifier
parseParenOp = do
    mPt <- peekPosToken
    case mPt of
        Just (PosToken _ TokenLeftParen) -> do
            _ <- consumeToken
            pt <- consumeToken
            case tokenValue pt of
                TokenOperator ident -> expectToken TokenRightParen "')'" *> pure ident
                TokenColon -> expectToken TokenRightParen "')'" *> pure (Identifier ":")
                _ -> parseFailure (expectedAt "operator" pt)
        _ -> empty

braces :: Parser a -> Parser a
braces parser =
    expectToken TokenLeftBrace "'{'" *> parser <* expectToken TokenRightBrace "'}'"

-- | The items of a brace-delimited (usually layout-inserted) block, between
-- its braces. Items may be separated, preceded and followed by single ';'s.
-- Any token other than ';' or '}' must begin an item, so each item is
-- committed: a malformed item is reported where it goes wrong rather than as
-- a missing '}' at its first token.
blockItems :: Parser a -> Parser [a]
blockItems item = optionalSemicolon *> items
  where
    items = do
        next <- peekToken
        case next of
            Nothing -> pure []
            Just TokenRightBrace -> pure []
            _ -> do
                parsed <- committed item
                optionalSemicolon
                (parsed :) <$> items

-- | Like 'blockItems', for a block that must not be empty.
blockItems1 :: Text -> Parser a -> Parser [a]
blockItems1 description item = do
    optionalSemicolon
    next <- peekToken
    case next of
        Just TokenRightBrace -> expected description
        _ -> blockItems item

separatedBy :: Parser a -> Token -> Text -> Parser [a]
separatedBy parser separator description =
    ((:) <$> parser <*> many (expectToken separator description *> parser)) <|> pure []

optionalSemicolon :: Parser ()
optionalSemicolon = () <$ optional (expectToken TokenSemicolon "';'")
