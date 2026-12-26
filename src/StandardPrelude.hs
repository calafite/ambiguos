{-# LANGUAGE TemplateHaskell #-}

-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-25

{- | the text of the standard prelude, copied into the checker when it is built.

the checker trusts the names of the prelude in two places, see core.gate, and reads the operators that
the prelude declares by rules of its own, see typechecker.operators. a file name or a directory says
nothing about what a file holds, so the trust is given to a text and not to a place: only a module with
exactly this text is the prelude, wherever it lies. a prelude that was changed after the checker was
built is a library like any other.
-}
module StandardPrelude (
    isStandardPrelude,
) where

import Data.Text (Text)
import qualified Data.Text as Text
import qualified Data.Text.IO as TextIO
import Language.Haskell.TH (litE, runIO, stringL)
import Language.Haskell.TH.Syntax (addDependentFile, makeRelativeToProject)
import System.IO (IOMode (ReadMode), hSetEncoding, utf8, withFile)

-- | the prelude as it was when the checker was built. a change of the file builds this module again.
standardPrelude :: Text
standardPrelude =
    Text.pack
        $( do
            path <- makeRelativeToProject "prelude.amb"
            addDependentFile path
            contents <- runIO (withFile path ReadMode (\file -> hSetEncoding file utf8 >> TextIO.hGetContents file))
            litE (stringL (Text.unpack contents))
         )

-- | tell whether the text of a module is the standard prelude.
isStandardPrelude :: Text -> Bool
isStandardPrelude = (== standardPrelude)
