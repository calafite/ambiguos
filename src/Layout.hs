{-# LANGUAGE OverloadedStrings #-}

module Layout (
    insertLayout
) where

import Lexer (PosToken (..), Token (..), TokenOrigin (..))
import Diagnostics (SourcePos (..))

-- | Insert virtual '{', '}', ';' tokens to implement the Haskell offside rule,
-- given the tokens and the position just after the last one, where blocks
-- still open at the end of the input are closed. Inserted tokens record their
-- 'TokenOrigin', so errors can describe what the user wrote there.
insertLayout :: SourcePos -> [PosToken] -> [PosToken]
insertLayout endPos tokens = go [] 1 tokens
  where
    -- stack: columns and whether the block was inserted by layout (top = head)
    -- prevLine: line number of the previous token
    go stack _ [] =
        [PosTokenFrom endPos TokenRightBrace InsertedAtEnd | (_, True) <- stack]
    go stack prevLine (t : ts) =
        let pos = tokenPos t
            col = posColumn pos
            line = posLine pos
            isNewLine = line > prevLine

            -- A token inserted by layout just before this one.
            virtual token = PosTokenFrom pos token (InsertedBefore (tokenValue t))

            -- Close layout blocks whose column is strictly greater than col
            (closeTokens, stack') = closeBlocks (virtual TokenRightBrace) stack col

            openLayout tok =
                let ncol = nextTokenCol ts (col + 1)
                    nline = nextTokenLine ts line
                    opening = case ts of
                        next : _ -> InsertedBefore (tokenValue next)
                        [] -> InsertedAtEnd
                 in [tok, PosTokenFrom pos TokenLeftBrace opening]
                    ++ go ((ncol, True) : stack') nline ts

            needsSemicolon = isNewLine && case stack' of
                ((c, _) : _) -> col == c
                _ -> False

            semiPrefix = [virtual TokenSemicolon | needsSemicolon]

            result = case tokenValue t of
                -- Layout trigger: if not followed by explicit '{', open layout block
                TokenKeywordLet | not (nextIsBrace ts) -> semiPrefix ++ openLayout t
                -- No layout block has an item that starts with `where`, so a
                -- `where` on a new line at the column of the enclosing
                -- virtual block closes that block (Haskell's parse-error(t)
                -- rule): after case branches at its column, it belongs to
                -- the equation around the `case`.
                TokenKeywordWhere
                    | isNewLine
                    , (blockColumn, True) : outer <- stack'
                    , blockColumn == col ->
                        virtual TokenRightBrace : go outer prevLine (t : ts)
                TokenKeywordWhere | not (nextIsBrace ts) -> openLayout t
                TokenKeywordDo | not (nextIsBrace ts) -> semiPrefix ++ openLayout t
                TokenKeywordOf | not (nextIsBrace ts) -> openLayout t
                -- `in` closes the nearest virtual `let` block before the
                -- parser sees the keyword. Explicit braces remain explicit.
                TokenKeywordIn | closesVirtualBlock stack' ->
                    virtual TokenRightBrace : t : go (drop 1 stack') line ts
                -- Explicit '{': push its column
                TokenLeftBrace -> t : go ((col, False) : stack') line ts
                -- Explicit '}': close any inner virtual blocks, then pop one explicit block
                TokenRightBrace ->
                    let (vCloses, stackAfterVirtual) = closeVirtualForExplicit (virtual TokenRightBrace) stack'
                     in vCloses ++ [t] ++ go (drop 1 stackAfterVirtual) line ts
                -- New line at same column as top of stack: insert ';'
                _ | needsSemicolon ->
                    virtual TokenSemicolon : t : go stack' line ts
                _ -> t : go stack' line ts

            in closeTokens ++ result

    -- Close layout blocks whose column > col, each with the given virtual
    -- '}'. Returns (virtual '}' tokens, remaining stack).
    closeBlocks :: PosToken -> [(Int, Bool)] -> Int -> ([PosToken], [(Int, Bool)])
    closeBlocks _ [] _ = ([], [])
    closeBlocks closing ((c, isVirtual) : cs) col
        | isVirtual && col < c =
            let (ts, rest) = closeBlocks closing cs col
             in (closing : ts, rest)
        | otherwise = ([], (c, isVirtual) : cs)

    closesVirtualBlock :: [(Int, Bool)] -> Bool
    closesVirtualBlock ((_, True) : _) = True
    closesVirtualBlock _ = False

    closeVirtualForExplicit :: PosToken -> [(Int, Bool)] -> ([PosToken], [(Int, Bool)])
    closeVirtualForExplicit closing ((_, True) : rest) =
        let (ts, rest') = closeVirtualForExplicit closing rest
         in (closing : ts, rest')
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
