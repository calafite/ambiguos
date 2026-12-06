{-# LANGUAGE OverloadedStrings #-}

module Parser.Error
    ( renderParseError
    , renderParseErrorWithSource
    ) where

import Data.Text (Text)
import qualified Data.Text as Text
import Diagnostics (SourceSpan (..), formatSourceSnippet)
import Lexer (LexError (..), SourcePos (..), prettyToken, renderLexError)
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
        let msg = "Syntax error: Expected " <> expected <> ", but found " <> prettyToken found
         in case mSource of
                Just src -> formatSourceSnippet mFile src (SourceSpan pos pos) msg
                Nothing -> formatLoc mFile (Just pos) <> msg
    UnexpectedToken token pos ->
        let msg = "Syntax error: Unexpected token " <> prettyToken token
         in case mSource of
                Just src -> formatSourceSnippet mFile src (SourceSpan pos pos) msg
                Nothing -> formatLoc mFile (Just pos) <> msg
  where
    formatLoc (Just fp) (Just pos) =
        Text.pack fp <> ":" <> Text.pack (show (posLine pos)) <> ":" <> Text.pack (show (posColumn pos)) <> ": "
    formatLoc Nothing (Just pos) =
        "Line " <> Text.pack (show (posLine pos)) <> ", col " <> Text.pack (show (posColumn pos)) <> ": "
    formatLoc (Just fp) Nothing = Text.pack fp <> ": "
    formatLoc Nothing Nothing = ""
