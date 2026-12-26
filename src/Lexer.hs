{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}

-- author: Walter Linhares
-- created: 2026-10-31
-- modified: 2026-12-26

module Lexer (
    SourcePos (..),
    PosToken (PosTokenFrom, PosToken, tokenPos, tokenValue, tokenOrigin),
    TokenOrigin (..),
    Token (..),
    LexError (..),
    tokenize,
    tokenizeWithEnd,
    renderLexError,
    prettyToken,
    isConstructorOperator,
) where

import AST (AccessConstant, AxiomConstant, Identifier (..), QuotientConstant, accessConstants, accessName, axiomConstants, axiomName, quotientConstants, quotientName)
import Automata.DFA (compileNFAToDFA, matchPrefixDFA)
import Automata.NFA (compileRegexToNFA)
import Automata.Types (DFA, Regex (..), matchAny)
import Data.Char (digitToInt, isAlpha, isAlphaNum, isHexDigit, isSpace, isUpper)
import Data.Maybe (listToMaybe, mapMaybe)
import Data.Text (Text)
import LiteralSemantics (characterFromCode)
import qualified Data.Text as Text
import Diagnostics (SourcePos (..))

initialPos :: SourcePos
initialPos = SourcePos 1 1

advancePosChar :: SourcePos -> Char -> SourcePos
advancePosChar (SourcePos l _) '\n' = SourcePos (l + 1) 1
advancePosChar (SourcePos l c) '\t' = SourcePos l (c + 4)
advancePosChar (SourcePos l c) _ = SourcePos l (c + 1)

-- | advance a source position over every character of a string.
advancePosString :: SourcePos -> String -> SourcePos
advancePosString = foldl advancePosChar

data Token
    = TokenKeywordType
    | TokenKeywordProp
    | TokenKeywordTypeDecl
    | TokenKeywordPartial
    | TokenKeywordData
    | TokenKeywordWhere
    | TokenKeywordCase
    | TokenKeywordOf
    | TokenKeywordLet
    | TokenKeywordIn
    | TokenKeywordIf
    | TokenKeywordThen
    | TokenKeywordElse
    | TokenKeywordDo
    | TokenKeywordOtherwise
    | TokenKeywordId
    | TokenKeywordRefl
    | TokenKeywordJ
    | TokenKeywordVoid
    | TokenKeywordAbort
    | TokenKeywordByRun
    | TokenKeywordInfixL
    | TokenKeywordInfixR
    | TokenKeywordInfix
    | TokenKeywordAs
    | TokenKeywordReturn
    | TokenDot
    | TokenDoubleColon
    | TokenFatArrow
    | TokenAt
    | TokenLeftArrow
    | TokenKeywordModule
    | TokenKeywordImport
    | TokenKeywordQualified
    | TokenKeywordHiding
    | TokenKeywordRecord
    | TokenKeywordClass
    | TokenKeywordInstance
    | TokenQuotient !QuotientConstant
    | TokenAxiom !AxiomConstant
    | TokenAccess !AccessConstant
    | TokenKeywordInt
    | TokenKeywordFloat
    | TokenKeywordChar
    | TokenKeywordString
    | TokenNatural Integer
    | TokenFloat Double
    | TokenChar Char
    | TokenString Text
    | TokenBackslash
    | TokenArrow
    | TokenColon
    | TokenEquals
    | TokenPipe
    | TokenSemicolon
    | TokenLeftParen
    | TokenRightParen
    | TokenLeftBracket
    | TokenRightBracket
    | TokenLeftBrace
    | TokenRightBrace
    | TokenComma
    -- | a hole: @?@ (anonymous) or @?name@. @?@ is the hole sigil, so it is
    -- not an operator character: @???@ is three holes, not an operator.
    | TokenHole (Maybe Identifier)
    -- | @_@: a wildcard pattern or binder, or an anonymous hole in a term.
    | TokenUnderscore
    | TokenOperator Identifier
    | TokenIdentifier Identifier
    deriving (Eq, Ord, Show)

-- | every reserved word with its token and the spellings that produce it.
keywordTable :: [(Token, Text, [Text])]
keywordTable =
    [ (TokenKeywordType, "Type", ["Type"])
    , (TokenKeywordProp, "Prop", ["Prop"])
    , (TokenKeywordTypeDecl, "type", ["type"])
    , (TokenKeywordPartial, "partial", ["partial"])
    , (TokenKeywordData, "data", ["data"])
    , (TokenKeywordWhere, "where", ["where"])
    , (TokenKeywordCase, "case", ["case"])
    , (TokenKeywordOf, "of", ["of"])
    , (TokenKeywordLet, "let", ["let"])
    , (TokenKeywordIn, "in", ["in"])
    , (TokenKeywordIf, "if", ["if"])
    , (TokenKeywordThen, "then", ["then"])
    , (TokenKeywordElse, "else", ["else"])
    , (TokenKeywordDo, "do", ["do"])
    , (TokenKeywordOtherwise, "otherwise", ["otherwise"])
    , (TokenKeywordId, "Id", ["Id"])
    , (TokenKeywordRefl, "Refl", ["Refl", "refl"])
    , (TokenKeywordJ, "J", ["J"])
    , (TokenKeywordVoid, "Void", ["Void"])
    , (TokenKeywordAbort, "abort", ["abort"])
    , (TokenKeywordByRun, "byRun", ["byRun"])
    , (TokenKeywordInfixL, "infixl", ["infixl"])
    , (TokenKeywordInfixR, "infixr", ["infixr"])
    , (TokenKeywordInfix, "infix", ["infix"])
    , (TokenKeywordAs, "as", ["as"])
    , (TokenKeywordReturn, "return", ["return"])
    , (TokenKeywordModule, "module", ["module"])
    , (TokenKeywordImport, "import", ["import"])
    , (TokenKeywordQualified, "qualified", ["qualified"])
    , (TokenKeywordHiding, "hiding", ["hiding"])
    , (TokenKeywordRecord, "record", ["record"])
    , (TokenKeywordClass, "class", ["class"])
    , (TokenKeywordInstance, "instance", ["instance"])
    , (TokenKeywordInt, "Int", ["Int"])
    , (TokenKeywordFloat, "Float", ["Float"])
    , (TokenKeywordChar, "Char", ["Char"])
    , (TokenKeywordString, "String", ["String"])
    ]

-- | a token with its source position and origin.
data PosToken = PosTokenFrom
    { tokenPos :: !SourcePos
    , tokenValue :: !Token
    , tokenOrigin :: !TokenOrigin
    }
    deriving (Eq, Ord, Show)

-- | whether the user wrote a token or the layout algorithm inserted it, so
-- that errors at an inserted (virtual) @{@, @;@ or @}@ can describe what the
-- user actually wrote there instead of an invisible token.
data TokenOrigin
    = Written
    -- | inserted by layout just before this token, which the user wrote.
    | InsertedBefore !Token
    -- | inserted by layout at the end of the input.
    | InsertedAtEnd
    deriving (Eq, Ord, Show)

-- | a token the user wrote. matching ignores the origin, so the parser treats
-- written and layout-inserted tokens alike.
pattern PosToken :: SourcePos -> Token -> PosToken
pattern PosToken pos token <- PosTokenFrom pos token _
    where
        PosToken pos token = PosTokenFrom pos token Written

{-# COMPLETE PosToken #-}

data LexError
    = UnexpectedCharacter !SourcePos !Char
    | UnterminatedBlockComment !SourcePos
    | UnterminatedString !SourcePos
    | InvalidEscape !SourcePos !Char
    | -- | the escape of a code point that is not a character, with its digits.
      SurrogateEscape !SourcePos !Text
    | InvalidCharLiteral !SourcePos
    deriving (Eq, Show)

prettyToken :: Token -> Text
prettyToken token = case lookup token [(keyword, spelling) | (keyword, spelling, _) <- keywordTable] of
    Just spelling -> "'" <> spelling <> "'"
    Nothing -> prettyOtherToken token

prettyOtherToken :: Token -> Text
prettyOtherToken tok = case tok of
    TokenDot           -> "'.'"
    TokenDoubleColon   -> "'::'"
    TokenFatArrow      -> "'=>'"
    TokenAt            -> "'@'"
    TokenLeftArrow     -> "'<-'"
    TokenNatural n -> Text.pack (show n)
    TokenFloat n -> Text.pack (show n)
    TokenChar c -> "'" <> Text.singleton c <> "'"
    TokenString s -> "\"" <> s <> "\""
    TokenBackslash -> "'\\\\'"
    TokenArrow -> "'->'"
    TokenColon -> "':'"
    TokenEquals -> "'='"
    TokenPipe -> "'|'"
    TokenSemicolon -> "';'"
    TokenLeftParen -> "'('"
    TokenRightParen -> "')'"
    TokenLeftBracket -> "'['"
    TokenRightBracket -> "']'"
    TokenLeftBrace -> "'{'"
    TokenRightBrace -> "'}'"
    TokenComma -> "','"
    TokenHole Nothing -> "'?'"
    TokenHole (Just (Identifier name)) -> "'?" <> name <> "'"
    TokenUnderscore -> "'_'"
    TokenOperator (Identifier op) -> "'" <> op <> "'"
    TokenIdentifier (Identifier ident) -> "'" <> ident <> "'"
    TokenQuotient constant -> "'" <> quotientName constant <> "'"
    TokenAxiom constant -> "'" <> axiomName constant <> "'"
    TokenAccess constant -> "'" <> accessName constant <> "'"
    _ -> error "prettyOtherToken: keyword token"

compileRegex :: Regex -> DFA
compileRegex = compileNFAToDFA . compileRegexToNFA

alphaChars :: [Char]
alphaChars = ['a' .. 'z'] ++ ['A' .. 'Z'] ++ ['_']

digitChars :: [Char]
digitChars = ['0' .. '9']

opSymbols :: [Char]
opSymbols = "+-*/<>=!&|$%^~.:"

punctuationTable :: [(Char, Token)]
punctuationTable =
    [ ('@', TokenAt)
    , ('\\', TokenBackslash)
    , (':', TokenColon)
    , (';', TokenSemicolon)
    , ('(', TokenLeftParen)
    , (')', TokenRightParen)
    , ('[', TokenLeftBracket)
    , (']', TokenRightBracket)
    , ('{', TokenLeftBrace)
    , ('}', TokenRightBrace)
    , (',', TokenComma)
    ]

dfaIdentifier :: DFA
dfaIdentifier = compileRegex (Concat startPattern (Star restPattern))
  where
    startPattern = matchAny alphaChars
    restPattern = matchAny (alphaChars ++ digitChars)

dfaNatural :: DFA
dfaNatural = compileRegex (Concat digits (Star digits))
  where
    digits = matchAny digitChars

dfaFloat :: DFA
dfaFloat = compileRegex (Concat digits (Union (Concat (Literal '.') (Concat digits (Union Epsilon exponentPart))) exponentPart))
  where
    digit = matchAny digitChars
    digits = Concat digit (Star digit)
    exponentPart = Concat (matchAny "eE") (Concat (Union Epsilon (matchAny "+-")) digits)

dfaHole :: DFA
dfaHole = compileRegex (Concat (Literal '?') (Star (matchAny (alphaChars ++ digitChars))))

dfaOperator :: DFA
dfaOperator = compileRegex (Concat symbol (Star symbol))
  where
    symbol = matchAny opSymbols

dfaDot :: DFA
dfaDot = compileRegex (Literal '.')

dfaPunctuation :: DFA
dfaPunctuation = compileRegex (matchAny (map fst punctuationTable))

-- | the runs of operator characters that are reserved symbols rather than
-- operators. as in Haskell, the lexer reads the longest run of operator
-- characters (maximal munch), and the run is reserved only if all of it is
-- one of these, so @<->@, @->>@ and @::>@ are ordinary operators. (@\\@ and
-- @\@@ are not operator characters, so they are always punctuation.)
reservedSymbols :: [(String, Token)]
reservedSymbols =
    [ ("->", TokenArrow)
    , ("::", TokenDoubleColon)
    , ("=>", TokenFatArrow)
    , ("<-", TokenLeftArrow)
    , (":", TokenColon)
    , ("=", TokenEquals)
    , ("|", TokenPipe)
    ]

-- | a `.` lexes as `TokenDot` (for `r.field` / `Module.name`) only when it is
-- not surrounded by whitespace: prev non-space char must be identifier-like
-- (letter/digit/`_`/`)``]`/`}`) and next char must be identifier-like.
isDotOp :: Char -> Char -> Bool
isDotOp prevNxt nextChar =
    isDotPrev prevNxt && isIdentStart nextChar
  where
    isDotPrev c = isAlphaNum c || c == '_' || c `elem` [')', ']', '}']
    isIdentStart c = isAlphaNum c || c == '_'

data TokenRule = TokenRule
    { ruleEnabled :: Char -> String -> Bool
    , ruleDfa :: DFA
    , ruleBuildToken :: String -> Token
    }

tokenRules :: [TokenRule]
tokenRules =
    [ TokenRule always dfaFloat (TokenFloat . read)
    , TokenRule always dfaNatural (TokenNatural . read)
    , TokenRule always dfaHole buildHole
    , TokenRule dotGuard dfaDot (const TokenDot)
    , TokenRule always dfaIdentifier (classifyIdentifier . Text.pack)
    , TokenRule always dfaOperator classifyOperator
    , TokenRule always dfaPunctuation buildPunctuation
    ]
  where
    always _ _ = True
    dotGuard prevNonSpace (_ : nextChar : _) = isDotOp prevNonSpace nextChar
    dotGuard _ _ = False
    buildHole (_ : identChars)
        | null identChars = TokenHole Nothing
        | otherwise = TokenHole (Just (Identifier (Text.pack identChars)))
    buildHole [] = TokenHole Nothing
    buildPunctuation [c] = case lookup c punctuationTable of
        Just token -> token
        Nothing -> error ("buildPunctuation: unexpected character " ++ [c])
    buildPunctuation s = error ("buildPunctuation: unexpected token " ++ s)

classifyIdentifier :: Text -> Token
classifyIdentifier text =
    case [token | (token, _, spellings) <- keywordTable, text `elem` spellings] of
        token : _ -> token
        [] | text == "_" -> TokenUnderscore
        [] -> TokenIdentifier (Identifier text)

{- | turn the identifier that spells a quotient constant into its own token.

the five names are reserved like the other built-in forms, so a definition
cannot take one of them and the parser never has to tell a constant from a
variable. any other qualified name keeps its token.
-}
quotientToken :: Token -> Token
quotientToken token = case token of
    TokenIdentifier name -> maybe (axiomToken token) TokenQuotient (lookup name quotientSpellings)
    _ -> token
  where
    quotientSpellings = [(Identifier (quotientName constant), constant) | constant <- quotientConstants]

{- | turn the identifier that spells an axiom into its own token.

an axiom name is reserved like a quotient constant, so a definition cannot
take it and nothing can pass for the axiom. any other identifier keeps its token.
-}
axiomToken :: Token -> Token
axiomToken token = case token of
    TokenIdentifier name -> maybe (accessToken token) TokenAxiom (lookup name axiomSpellings)
    _ -> token
  where
    axiomSpellings = [(Identifier (axiomName constant), constant) | constant <- axiomConstants]

{- | turn the identifier that spells an accessibility constant into its own token.

only the two fixed spellings become accessibility constants, leaving the type
name and any other qualified name under that module untouched.
-}
accessToken :: Token -> Token
accessToken token = case token of
    TokenIdentifier name -> maybe token TokenAccess (lookup name accessSpellings)
    _ -> token
  where
    accessSpellings = [(Identifier (accessName constant), constant) | constant <- accessConstants]

-- | a whole run of operator characters: a reserved symbol if all of it is
-- one, otherwise an operator.
classifyOperator :: String -> Token
classifyOperator opStr = case lookup opStr reservedSymbols of
    Just token -> token
    Nothing -> TokenOperator (Identifier (Text.pack opStr))

matchTokenRules :: Char -> String -> Maybe (Token, String, String)
matchTokenRules prevNonSpace input = listToMaybe (mapMaybe tryRule tokenRules)
  where
    tryRule rule
        | not (ruleEnabled rule prevNonSpace input) = Nothing
        | otherwise = do
            (matched, restAfter) <- matchPrefixDFA (ruleDfa rule) input
            pure (ruleBuildToken rule matched, matched, restAfter)

tokenize :: Text -> Either LexError [PosToken]
tokenize = fmap fst . tokenizeWithEnd

-- | the tokens of a source text and the position just after its last token
-- (the start of the text when it has none).
tokenizeWithEnd :: Text -> Either LexError ([PosToken], SourcePos)
tokenizeWithEnd sourceText = do
    scanned <- scanLoop initialPos (Text.unpack sourceText) ' '
    let end = case scanned of
            [] -> initialPos
            _ -> snd (last scanned)
    pure (map fst scanned, end)
  where
    -- each token is paired with the position just after it.
    scanLoop _ [] _ = Right []
    scanLoop pos remaining@(headChar : rest) prevNonSpace
        | isSpace headChar =
            scanLoop (advancePosChar pos headChar) rest ' '
        | isLineComment remaining =
            let (comment, restAfter) = span (/= '\n') remaining
                pos' = advancePosString pos comment
             in scanLoop pos' restAfter prevNonSpace
        | take 2 remaining == "{-" =
            case skipBlockComment (advancePosString pos "{-") (1 :: Int) (drop 2 remaining) of
                Left err -> Left err
                Right (pos', afterBlock) -> scanLoop pos' afterBlock prevNonSpace
        | headChar == '"' = do
            (value, pos', restAfter) <- scanQuoted pos '"' rest
            ((PosToken pos (TokenString (Text.pack value)), pos') :) <$> scanLoop pos' restAfter '"'
        | headChar == '\'' = do
            (value, pos', restAfter) <- scanQuoted pos '\'' rest
            case value of
                [c] -> ((PosToken pos (TokenChar c), pos') :) <$> scanLoop pos' restAfter '\''
                _ -> Left (InvalidCharLiteral pos)
        | Just (token, matched, restAfter) <- qualify (matchTokenRules prevNonSpace remaining) =
            let pos' = advancePosString pos matched
             in ((PosToken pos (quotientToken token), pos') :) <$> scanLoop pos' restAfter (last matched)
        | otherwise =
            Left (UnexpectedCharacter pos headChar)

    -- as in Haskell, two or more dashes start a line comment only when they
    -- are not part of a longer operator: @-->@ and @--|@ are operators.
    isLineComment input =
        take 2 input == "--" && all (== '-') (takeWhile (`elem` opSymbols) input)

    qualify (Just (TokenIdentifier _, matched@(c : _), restAfter))
        | isUpper c
        , Just qualified <- extendQualified matched restAfter =
            Just qualified
    qualify matchResult = matchResult

    skipBlockComment pos 0 text = Right (pos, text)
    skipBlockComment pos _ [] = Left (UnterminatedBlockComment pos)
    skipBlockComment pos depth ('{' : '-' : rest) =
        skipBlockComment (advancePosString pos "{-") (depth + 1) rest
    skipBlockComment pos depth ('-' : '}' : rest) =
        skipBlockComment (advancePosString pos "-}") (depth - 1) rest
    skipBlockComment pos depth (c : rest) =
        skipBlockComment (advancePosChar pos c) depth rest

    scanQuoted start quote input = go (advancePosChar start quote) input []
      where
        go _ [] _ = Left (UnterminatedString start)
        go pos (c : cs) acc
            | c == quote = Right (reverse acc, advancePosChar pos c, cs)
            | c == '\\' = do
                (decoded, pos', rest) <- scanEscape pos cs
                go pos' rest (decoded : acc)
            | c == '\n' = Left (UnterminatedString pos)
            | otherwise = go (advancePosChar pos c) cs (c : acc)

    scanEscape pos [] = Left (UnterminatedString pos)
    scanEscape pos (c : cs) = case c of
        'n' -> Right ('\n', advancePosString pos "\\n", cs)
        't' -> Right ('\t', advancePosString pos "\\t", cs)
        'r' -> Right ('\r', advancePosString pos "\\r", cs)
        '\\' -> Right ('\\', advancePosString pos "\\\\", cs)
        '"' -> Right ('"', advancePosString pos "\\\"", cs)
        '\'' -> Right ('\'', advancePosString pos "\\'", cs)
        '0' -> Right ('\0', advancePosString pos "\\0", cs)
        'x' -> numericEscape pos 2 16 cs
        'u' -> numericEscape pos 4 16 cs
        other -> Left (InvalidEscape pos other)

    numericEscape pos count base chars =
        let (digits, rest) = splitAt count chars
         in if length digits == count && all isHexDigit digits
                then case characterFromCode (foldl (\n c -> n * base + toInteger (digitToInt c)) 0 digits) of
                    Just character -> Right (character, advancePosString pos ('\\' : take 1 chars <> digits), rest)
                    Nothing -> Left (SurrogateEscape pos (Text.pack digits))
                else Left (InvalidEscape pos (case chars of (c : _) -> c; [] -> '\\'))

-- | extends a module qualifier (an identifier starting with an upper-case
-- letter) over a directly following @.name@ or @.operator@, as in Haskell:
-- @R.Stack@, @Data.List.map@ and @R.<+>@ are single qualified tokens.
extendQualified :: String -> String -> Maybe (Token, String, String)
extendQualified qualifier ('.' : rest@(c : _))
    | isAlpha c || c == '_'
    , Just (segment, afterSegment) <- matchPrefixDFA dfaIdentifier rest =
        let qualified = qualifier ++ "." ++ segment
         in case extendQualified qualified afterSegment of
                Just longer | isUpper c -> Just longer
                _ -> Just (TokenIdentifier (Identifier (Text.pack qualified)), qualified, afterSegment)
    | c `elem` opSymbols
    , Just (operator, afterOperator) <- matchPrefixDFA dfaOperator rest =
        let qualified = qualifier ++ "." ++ operator
         in Just (TokenOperator (Identifier (Text.pack qualified)), qualified, afterOperator)
extendQualified _ _ = Nothing

-- | whether an operator names a constructor: like in Haskell, constructor
-- operators start with @:@ (after a module qualifier, as in @R.:>@). the list
-- constructor @:@ is one.
isConstructorOperator :: Identifier -> Bool
isConstructorOperator (Identifier name) = Text.isPrefixOf ":" (unqualified name)
  where
    unqualified text = case Text.uncons text of
        Just (c, _)
            | isUpper c
            , (qualifier, rest) <- Text.span (\q -> isAlphaNum q || q == '_') text
            , not (Text.null qualifier)
            , Just ('.', operator) <- Text.uncons rest ->
                unqualified operator
        _ -> text

renderLexError :: LexError -> Text
renderLexError err = case err of
    UnexpectedCharacter pos c ->
        "Lexical error at line "
            <> Text.pack (show (posLine pos))
            <> ", col "
            <> Text.pack (show (posColumn pos))
            <> ": Unexpected character '"
            <> Text.singleton c
            <> "'"
    UnterminatedBlockComment pos ->
        "Lexical error at line "
            <> Text.pack (show (posLine pos))
            <> ", col "
            <> Text.pack (show (posColumn pos))
            <> ": Unterminated block comment '{- ... -}'"
    UnterminatedString pos ->
        "Lexical error at line " <> Text.pack (show (posLine pos)) <> ", col " <> Text.pack (show (posColumn pos)) <> ": Unterminated string or character literal"
    InvalidEscape pos c ->
        "Lexical error at line " <> Text.pack (show (posLine pos)) <> ", col " <> Text.pack (show (posColumn pos)) <> ": Invalid escape '\\" <> Text.singleton c <> "'"
    SurrogateEscape pos digits ->
        "Lexical error at line " <> Text.pack (show (posLine pos)) <> ", col " <> Text.pack (show (posColumn pos)) <> ": The code point " <> digits <> " is a surrogate and not a character"
    InvalidCharLiteral pos ->
        "Lexical error at line " <> Text.pack (show (posLine pos)) <> ", col " <> Text.pack (show (posColumn pos)) <> ": Invalid character literal"
