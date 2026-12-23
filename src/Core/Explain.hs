{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-23

{- | readable text for failures of the independent core.

the core reports failures as data. most of them are only useful to a person
who knows the checker, so they keep their plain printed form. two failures
every user can meet and act on get a sentence of their own. an exhausted
conversion budget says nothing about the program being wrong, only that two
terms were too costly to compare. a mismatch between terms that use a primitive
operation the core does not compute says the checker could not evaluate the
operation, which the elaborator did. both name the place where they happened.
-}
module Core.Explain (
    explainCoreError,
    explainValidationError,
) where

import AST (Identifier (..), PrimOp)
import Core.Check.Primitive (integerArity)
import Core.Error (CoreError (..))
import Core.Syntax (Term (..), alternativeBody)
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
    Nothing -> case primitivePlace validationError of
        Just (place, operation) -> "could not finish checking " <> place <> ": " <> primitiveSentence operation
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

-- | the sentence that explains a comparison the core cannot finish because it does not compute an operation.
primitiveSentence :: PrimOp -> Text
primitiveSentence operation =
    "the core does not compute the primitive operation "
        <> Text.pack (show operation)
        <> ", which the elaborator evaluates, so it cannot tell whether two terms that use it are equal"

{- | the place and the operation of a mismatch that involves an operation the core does not compute.

only a mismatch between two terms is read, and only when one of them uses an
operation outside the integer family. any other failure answers nothing.
-}
primitivePlace :: ValidationError -> Maybe (Text, PrimOp)
primitivePlace validationError = case validationError of
    InvalidGlobalType name failure -> (,) (quoted "the type of" name) <$> uncomputedIn failure
    InvalidGlobalDefinition name failure -> (,) (quoted "the definition" name) <$> uncomputedIn failure
    InvalidPartialBody name failure -> (,) (quoted "the body of" name) <$> uncomputedIn failure
    _ -> Nothing
  where
    uncomputedIn failure = case failure of
        TypeMismatch left right -> firstUncomputed (primitiveOperations left ++ primitiveOperations right)
        _ -> Nothing
    firstUncomputed operations = case [operation | operation <- operations, integerArity operation == Nothing] of
        operation : _ -> Just operation
        [] -> Nothing

-- | every primitive operation a term mentions, in order of appearance.
primitiveOperations :: Term -> [PrimOp]
primitiveOperations term = case term of
    PrimitiveOp operation -> [operation]
    Lambda _ domain body -> primitiveOperations domain ++ primitiveOperations body
    Application _ function argument -> primitiveOperations function ++ primitiveOperations argument
    Pi _ domain codomain -> primitiveOperations domain ++ primitiveOperations codomain
    Let annotation value body -> concatMap primitiveOperations [annotation, value, body]
    Case scrutinee motive alternatives -> concatMap primitiveOperations (scrutinee : motive : map alternativeBody alternatives)
    ByRun body -> primitiveOperations body
    _ -> []

-- | a label followed by a quoted name.
quoted :: Text -> Identifier -> Text
quoted label name = label <> " " <> quotedName name

-- | a name in single quotes.
quotedName :: Identifier -> Text
quotedName (Identifier name) = "'" <> name <> "'"
