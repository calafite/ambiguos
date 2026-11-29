{-# LANGUAGE OverloadedStrings #-}

module Layout (
    insertLayout
) where

import Lexer (PosToken (..), Token (..))
import Diagnostics (SourcePos (..))

-- | Insert virtual '{', '}', ';' tokens to implement the Haskell offside rule.
insertLayout :: [PosToken] -> [PosToken]
insertLayout tokens = go [] 1 tokens
  where
    -- stack: columns and whether the block was inserted by layout (top = head)
    -- prevLine: line number of the previous token
    go stack prevLine [] =
        let eofPos = SourcePos prevLine 1
         in [PosToken eofPos TokenRightBrace | (_, True) <- stack]
    go stack prevLine (t : ts) =
        let pos = tokenPos t
            col = posColumn pos
            line = posLine pos
            isNewLine = line > prevLine

            -- Close layout blocks whose column is strictly greater than col
            (closeTokens, stack') = closeBlocks pos stack col

            openLayout tok =
                let ncol = nextTokenCol ts (col + 1)
                    nline = nextTokenLine ts line
                 in [tok, PosToken pos TokenLeftBrace]
                    ++ go ((ncol, True) : stack') nline ts

            needsSemicolon = isNewLine && case stack' of
                ((c, _) : _) -> col == c
                _ -> False

            semiPrefix = [PosToken pos TokenSemicolon | needsSemicolon]

            result = case tokenValue t of
                -- Layout trigger: if not followed by explicit '{', open layout block
                TokenKeywordLet | not (nextIsBrace ts) -> semiPrefix ++ openLayout t
                TokenKeywordWhere | not (nextIsBrace ts) -> openLayout t
                TokenKeywordDo | not (nextIsBrace ts) -> semiPrefix ++ openLayout t
                TokenKeywordOf | not (nextIsBrace ts) -> openLayout t
                -- `in` closes the nearest virtual `let` block before the
                -- parser sees the keyword. Explicit braces remain explicit.
                TokenKeywordIn | closesVirtualBlock stack' ->
                    PosToken pos TokenRightBrace : t : go (drop 1 stack') line ts
                -- Explicit '{': push its column
                TokenLeftBrace -> t : go ((col, False) : stack') line ts
                -- Explicit '}': close any inner virtual blocks, then pop one explicit block
                TokenRightBrace ->
                    let (vCloses, stackAfterVirtual) = closeVirtualForExplicit pos stack'
                     in vCloses ++ [t] ++ go (drop 1 stackAfterVirtual) line ts
                -- New line at same column as top of stack: insert ';'
                _ | needsSemicolon ->
                    PosToken pos TokenSemicolon : t : go stack' line ts
                _ -> t : go stack' line ts

            in closeTokens ++ result

    -- Close layout blocks whose column > col. Returns (virtual '}' tokens, remaining stack).
    closeBlocks :: SourcePos -> [(Int, Bool)] -> Int -> ([PosToken], [(Int, Bool)])
    closeBlocks _ [] _ = ([], [])
    closeBlocks pos ((c, virtual) : cs) col
        | virtual && col < c =
            let (ts, rest) = closeBlocks pos cs col
             in (PosToken pos TokenRightBrace : ts, rest)
        | otherwise = ([], (c, virtual) : cs)

    closesVirtualBlock :: [(Int, Bool)] -> Bool
    closesVirtualBlock ((_, True) : _) = True
    closesVirtualBlock _ = False

    closeVirtualForExplicit :: SourcePos -> [(Int, Bool)] -> ([PosToken], [(Int, Bool)])
    closeVirtualForExplicit pos ((_, True) : rest) =
        let (ts, rest') = closeVirtualForExplicit pos rest
         in (PosToken pos TokenRightBrace : ts, rest')
    closeVirtualForExplicit _ rest = ([], rest)

    -- Column of next token, or default if none
    nextTokenCol [] def = def
    nextTokenCol (PosToken p _ : _) _ = posColumn p

    nextTokenLine (PosToken p _ : _) _ = posLine p
    nextTokenLine [] def = def

    -- Check if next token is explicit '{'
    nextIsBrace [] = False
    nextIsBrace (PosToken _ TokenLeftBrace : _) = True
    nextIsBrace _ = False
