{-# LANGUAGE OverloadedStrings #-}

module Repl.Input (
    cleanSource,
    isInputComplete,
    readMultiLine,
    readPasteMode
  ) where

import Data.Char (isAlpha, isAlphaNum, isSpace)
import Data.Text (Text)
import qualified Data.Text as Text
import System.Console.Haskeline (InputT, getInputLine)

-- | Remove line (`-- ...`) and block (`{- ... -}`) comments so that a trailing
-- dangling operator inside a comment is not mistaken for an incomplete input.
cleanSource :: Text -> Text
cleanSource = Text.pack . go (0 :: Int) . Text.unpack
  where
    go :: Int -> String -> String
    go _ [] = ""
    go depth ('{':'-':rest) = go (depth + 1) (drop 2 rest)
    go depth ('-':'}':rest) = go (max 0 (depth - 1)) (drop 2 rest)
    go 0 ('-':'-':rest) = go 0 (dropWhile (/= '\n') rest)
    go depth (_ : rest) | depth > 0 = go depth rest
    go depth (c : rest) = c : go depth rest

isInputComplete :: Text -> Bool
isInputComplete txt =
    let (delims, commentDepth, quote) = checkDelimiters (Text.unpack txt) [] (0 :: Int) Nothing False
        stripped = Text.stripEnd (cleanSource txt)
        firstLine = Text.takeWhile (/= '\n') stripped
        dangling = hasDanglingContinuation stripped
        signatureOnly = not (Text.any (== '\n') stripped) && isBareSignature firstLine
        signatureBlock = Text.isInfixOf "\n" txt && isBareSignature firstLine
        blankTerminated = Text.isSuffixOf "\n" txt
     in null delims && commentDepth == 0 && quote == Nothing && not dangling && not signatureOnly
            && (not signatureBlock || blankTerminated)

hasDanglingContinuation :: Text -> Bool
hasDanglingContinuation stripped =
    any (`Text.isSuffixOf` stripped) ["=", "\\", "->", "|", "where", "let", "in", "of", ","]

isBareSignature :: Text -> Bool
isBareSignature line
    | Text.takeWhile isSpace line /= "" = False
    | otherwise =
        let (rawName, suffix) = Text.breakOn "::" line
            name = Text.unpack (Text.stripEnd rawName)
         in not (Text.null suffix)
                && not (hasDefinitionEquals (Text.unpack suffix))
                && validName name

validName :: String -> Bool
validName name = validIdentifier name || validOperator name

validIdentifier :: String -> Bool
validIdentifier (first : rest) =
    (isAlpha first || first == '_') && all (\c -> isAlphaNum c || c == '_' || c == '\'') rest
validIdentifier [] = False

validOperator :: String -> Bool
validOperator ('(' : rest) = case reverse rest of
    ')' : reversedOperator ->
        let operator = reverse reversedOperator
         in not (null operator) && all isOperatorChar operator
    _ -> False
validOperator _ = False

isOperatorChar :: Char -> Bool
isOperatorChar c = not (isAlphaNum c || isSpace c || c `elem` ("(){}[],'\"" :: String))

hasDefinitionEquals :: String -> Bool
hasDefinitionEquals ('=' : '>' : rest) = hasDefinitionEquals rest
hasDefinitionEquals ('=' : _) = True
hasDefinitionEquals (_ : rest) = hasDefinitionEquals rest
hasDefinitionEquals [] = False

checkDelimiters :: String -> String -> Int -> Maybe Char -> Bool -> (String, Int, Maybe Char)
checkDelimiters [] stack depth quote _ = (stack, depth, quote)
checkDelimiters (c : rest) stack depth (Just q) escaped
    | escaped = checkDelimiters rest stack depth (Just q) False
    | c == '\\' = checkDelimiters rest stack depth (Just q) True
    | c == q = checkDelimiters rest stack depth Nothing False
    | otherwise = checkDelimiters rest stack depth (Just q) False
checkDelimiters ('-' : '-' : rest) stack depth Nothing _
    | depth == 0 = checkDelimiters (dropWhile (/= '\n') rest) stack depth Nothing False
checkDelimiters ('{' : '-' : rest) stack depth Nothing _ =
    checkDelimiters rest stack (depth + 1) Nothing False
checkDelimiters ('-' : '}' : rest) stack depth Nothing _ =
    checkDelimiters rest stack (max 0 (depth - 1)) Nothing False
checkDelimiters (c : rest) stack depth Nothing _
    | depth > 0 = checkDelimiters rest stack depth Nothing False
    | c == '(' = checkDelimiters rest (')' : stack) depth Nothing False
    | c == '[' = checkDelimiters rest (']' : stack) depth Nothing False
    | c == '{' = checkDelimiters rest ('}' : stack) depth Nothing False
    | c == '"' || c == '\'' = checkDelimiters rest stack depth (Just c) False
    | c `elem` [')', ']', '}'] =
        case stack of
            (top : xs) | top == c -> checkDelimiters rest xs depth Nothing False
            _ -> checkDelimiters rest stack depth Nothing False
    | otherwise = checkDelimiters rest stack depth Nothing False

readMultiLine :: Text -> InputT IO (Maybe Text)
readMultiLine current
    | isInputComplete current = pure (Just current)
    | otherwise = do
        mNext <- getInputLine "\ESC[2m  ›\ESC[0m "
        case mNext of
            Nothing -> pure (Just current)
            Just nextLine -> readMultiLine (current <> "\n" <> Text.pack nextLine)

readPasteMode :: [Text] -> InputT IO Text
readPasteMode acc = do
    mLine <- getInputLine "\ESC[2mpaste›\ESC[0m "
    case mLine of
        Nothing -> pure (Text.unlines (reverse acc))
        Just line
            | all isSpace line -> pure (Text.unlines (reverse acc))
            | otherwise -> readPasteMode (Text.pack line : acc)
