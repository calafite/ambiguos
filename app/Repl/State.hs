module Repl.State (
    ReplState (..),
    emptyReplState,
    withLoadedFile,
    withShowImplicits,
    withLastGoals,
    withCheckedContext
  ) where

import Pretty (PrettyConfig (..), defaultPrettyConfig)
import TypeChecker (Context (..), Goal, emptyContext)

data ReplState = ReplState
    { replContext       :: !Context
    , replLastFile      :: !(Maybe FilePath)
    , replLastGoals     :: ![Goal]
    , replPrettyConfig  :: !PrettyConfig
    }

emptyReplState :: ReplState
emptyReplState = ReplState emptyContext Nothing [] defaultPrettyConfig

withLoadedFile :: FilePath -> Context -> ReplState -> ReplState
withLoadedFile filePath newCtx ReplState{replPrettyConfig = cfg} =
    ReplState newCtx (Just filePath) [] (cfg{prettyFixities = contextFixities newCtx})

withShowImplicits :: Bool -> ReplState -> ReplState
withShowImplicits showImplicits s =
    s{replPrettyConfig = defaultPrettyConfig{prettyShowImplicits = showImplicits, prettyFixities = contextFixities (replContext s)}}

withLastGoals :: [Goal] -> ReplState -> ReplState
withLastGoals goals s = s{replLastGoals = goals}

withCheckedContext :: Context -> [Goal] -> ReplState -> ReplState
withCheckedContext updatedContext goals s = s
    { replContext = updatedContext
    , replPrettyConfig = (replPrettyConfig s){prettyFixities = contextFixities updatedContext}
    , replLastGoals = goals
    }
