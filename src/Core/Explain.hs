{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-23

{- | readable text for failures of the independent core.

the core reports failures as data. most of them are only useful to a person
who knows the checker, so they keep their plain printed form. the one failure
every user can meet and act on is an exhausted conversion budget: it says
nothing about the program being wrong, only that two terms were too costly to
compare. it gets a sentence of its own, with the place where it happened.
-}
module Core.Explain (
    explainCoreError,
    explainValidationError,
) where

import AST (Identifier (..))
import Core.Error (CoreError (..))
import Core.Validate (ValidationError (..))
import Data.Text (Text)
import qualified Data.Text as Text

{- | render a core failure.

an exhausted conversion budget becomes a sentence that says the check was not
finished. every other failure is printed as it is.
-}
explainCoreError :: CoreError -> Text
explainCoreError coreError = case coreError of
    ConversionFuelExhausted -> budgetSentence
    other -> Text.pack (show other)

{- | render a validation failure, naming where an exhausted budget happened.

a failure that wraps an exhausted conversion budget says which type,
definition, datatype or constructor could not be checked. every other failure
is printed as it is.
-}
explainValidationError :: ValidationError -> Text
explainValidationError validationError = case budgetPlace validationError of
    Just place -> "could not finish checking " <> place <> ": " <> budgetSentence
    Nothing -> Text.pack (show validationError)

-- | the sentence that explains an exhausted conversion budget.
budgetSentence :: Text
budgetSentence = "comparing two terms used up the conversion step budget, so the checker cannot tell whether they are equal; the terms are too large or too costly to compare"

-- | the place an exhausted budget was spent on, when a validation failure is one.
budgetPlace :: ValidationError -> Maybe Text
budgetPlace validationError = case validationError of
    InvalidGlobalType name ConversionFuelExhausted -> Just (quoted "the type of" name)
    InvalidGlobalDefinition name ConversionFuelExhausted -> Just (quoted "the definition" name)
    InvalidDataType name ConversionFuelExhausted -> Just (quoted "the datatype" name)
    InvalidConstructorType owner constructor ConversionFuelExhausted -> Just (quoted "the constructor" constructor <> " of " <> quotedName owner)
    InvalidPartialWitness name ConversionFuelExhausted -> Just (quoted "the witness of" name)
    InvalidPartialBody name ConversionFuelExhausted -> Just (quoted "the body of" name)
    InvalidRunFact name ConversionFuelExhausted -> Just (quoted "the run fact" name)
    _ -> Nothing

-- | a label followed by a quoted name.
quoted :: Text -> Identifier -> Text
quoted label name = label <> " " <> quotedName name

-- | a name in single quotes.
quotedName :: Identifier -> Text
quotedName (Identifier name) = "'" <> name <> "'"
