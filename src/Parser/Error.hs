{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-11-29
-- modified: 2026-12-25
module Parser.Error
    ( renderParseError
    , renderParseErrorWithSource
    ) where

import Data.Text (Text)
import qualified Data.Text as Text
import Diagnostics (SourceSpan (..), formatSourceSnippet)
import Lexer (LexError (..), SourcePos (..), Token (..), TokenOrigin (..), prettyToken, renderLexError)
import Parser.Monad (ParseError (..))

renderParseError :: ParseError -> Text
renderParseError = renderParseErrorWithSource Nothing Nothing

renderParseErrorWithSource :: Maybe FilePath -> Maybe Text -> ParseError -> Text
renderParseErrorWithSource mFile mSource err = case err of
    ErrorLexical lexErr -> case mSource of
        Just src ->
            let pos = case lexErr of
                    UnexpectedCharacter p _ -> p
                    UnterminatedBlockComment p -> p
                    UnterminatedString p -> p
                    InvalidEscape p _ -> p
                    SurrogateEscape p _ -> p
                    InvalidCharLiteral p -> p
                msg = renderLexError lexErr
             in formatSourceSnippet mFile src (SourceSpan pos pos) msg
        Nothing -> renderLexError lexErr
    UnexpectedEndOfInput mPos ->
        let msg = "Syntax error: Unexpected end of input."
         in case (mSource, mPos) of
                (Just src, Just pos) -> formatSourceSnippet mFile src (SourceSpan pos pos) msg
                _ -> formatLoc mFile mPos <> msg
    ExpectedToken expected found pos ->
        located pos ("Syntax error: Expected " <> expected <> ", but found " <> prettyToken found)
    UnexpectedToken token pos ->
        located pos ("Syntax error: Unexpected token " <> prettyToken token)
    ExpectedAtLayout expected token origin pos ->
        located pos ("Syntax error: Expected " <> expected <> ", but " <> layoutFinding token origin pos)
    UnexpectedLayout token origin pos ->
        located pos ("Syntax error: Unexpected " <> layoutSurprise token origin pos)
  where
    located pos msg = case mSource of
        Just src -> formatSourceSnippet mFile src (SourceSpan pos pos) msg
        Nothing -> formatLoc mFile (Just pos) <> msg
    formatLoc (Just fp) (Just pos) =
        Text.pack fp <> ":" <> Text.pack (show (posLine pos)) <> ":" <> Text.pack (show (posColumn pos)) <> ": "
    formatLoc Nothing (Just pos) =
        "Line " <> Text.pack (show (posLine pos)) <> ", col " <> Text.pack (show (posColumn pos)) <> ": "
    formatLoc (Just fp) Nothing = Text.pack fp <> ": "
    formatLoc Nothing Nothing = ""

-- | What the user wrote where layout inserted a token, completing
-- "Expected X, but ...".
layoutFinding :: Token -> TokenOrigin -> SourcePos -> Text
layoutFinding token origin pos = case (token, origin) of
    (_, InsertedAtEnd) -> "reached the end of input"
    (TokenSemicolon, InsertedBefore next) -> startsNewItem next pos
    (TokenRightBrace, InsertedBefore next) -> "the indented block ends before " <> prettyToken next
    (_, InsertedBefore next) -> "an indented block starts at " <> prettyToken next
    (_, Written) -> "found " <> prettyToken token

-- | What the user wrote where layout inserted a token, completing
-- "Unexpected ...".
layoutSurprise :: Token -> TokenOrigin -> SourcePos -> Text
layoutSurprise token origin pos = case (token, origin) of
    (_, InsertedAtEnd) -> "end of input"
    (TokenSemicolon, InsertedBefore next) -> "new line: " <> startsNewItem next pos
    (TokenRightBrace, InsertedBefore next) -> "end of the indented block before " <> prettyToken next
    (_, InsertedBefore next) -> "start of an indented block at " <> prettyToken next
    (_, Written) -> "token " <> prettyToken token

startsNewItem :: Token -> SourcePos -> Text
startsNewItem next pos =
    prettyToken next <> " at column " <> Text.pack (show (posColumn pos)) <> " starts a new item of the indented block"
