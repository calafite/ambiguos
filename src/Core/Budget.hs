{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-25

{- | the option that raises the step budget of the core.

one comparison of the core may take a fixed number of steps, and a program that needs more is refused. a
larger budget only lets the core look longer: it never accepts what the core has not read to the end.
-}
module Core.Budget (
    budgetOption,
    takeBudget,
) where

import Core.Syntax (defaultReductionBudget)
import Data.Text (Text)
import qualified Data.Text as Text
import Text.Read (readMaybe)

-- | how the option is written.
budgetOption :: String
budgetOption = "--core-steps"

{- | split the option from the other arguments of a command line, wherever it stands.
fails when the number is missing, is not a number or is below the usual budget, and when the option is given twice.
-}
takeBudget :: [String] -> Either Text (Maybe Int, [String])
takeBudget arguments = case break (== budgetOption) arguments of
    (_, []) -> Right (Nothing, arguments)
    (_, [_]) -> Left misuse
    (before, _ : written : after)
        | budgetOption `elem` after -> Left misuse
        | Just steps <- readMaybe written, steps >= defaultReductionBudget -> Right (Just steps, before ++ after)
        | otherwise -> Left misuse
  where
    misuse = Text.pack budgetOption <> " takes one number of steps, not below " <> Text.pack (show defaultReductionBudget)
