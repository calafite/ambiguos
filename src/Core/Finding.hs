{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-25

{- | what the independent core found wrong with a checked context.

every finding is an error. a construct that the lowering cannot read and a check that used up its step
budget are errors too, although the core has said nothing about the program then: whatever the
elaborator got wrong in such a definition would be seen by nobody. the one exception is a hole that
was reported to the user as a goal, since a program with a goal is not accepted either way.
-}
module Core.Finding (
    CoreFinding (..),
    lowerFinding,
    validationFinding,
    coreErrorFinding,
    explainUnread,
    renderFinding,
    runFinding,
) where

import AST (Expression (MetaVar), Identifier)
import Core.Error (CoreError (..))
import Core.Explain (explainCoreError, explainLowerError, explainValidationError)
import Core.Lower (LowerError (..), coreDefRefs)
import Core.Validate (ValidationError (..))
import Data.Set (Set)
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import Pretty (prettyIdentifier)

-- | one failure of the core: the definition it belongs to, the sentence that
-- words it, and whether it only meets a hole that the user was told about.
data CoreFinding = CoreFinding
    { findingSubject :: !(Maybe Identifier)
    , findingMessage :: !Text
    , findingIsGoal :: !Bool
    }
    deriving (Eq, Show)

-- | the finding for a failure to lower one definition, where the numbers given
-- are the metavariables that stand for goals the user was told about.
lowerFinding :: Set Int -> Maybe Identifier -> LowerError -> CoreFinding
lowerFinding goalIds subject failure =
    CoreFinding subject (explainLowerError failure) (isReportedGoal goalIds failure)

-- | the finding for a failure of the validation of a lowered environment.
validationFinding :: ValidationError -> CoreFinding
validationFinding failure = CoreFinding Nothing (explainValidationError failure) False

-- | the finding for a recorded run that is not a fact.
runFinding :: Text -> CoreFinding
runFinding message = CoreFinding Nothing message False

-- | the finding for a type error in one lowered expression.
coreErrorFinding :: CoreError -> CoreFinding
coreErrorFinding failure = CoreFinding Nothing (explainCoreError failure) False

{- | adds to a mismatch the definitions in it that the core could not read, given all of those.
such a definition keeps its type and has no body in the core, so it does not compute there, and two
terms that are equal only by computing it are a mismatch.
-}
explainUnread :: Set Identifier -> ValidationError -> CoreFinding -> CoreFinding
explainUnread unread failure finding
    | Set.null mentioned = finding
    | otherwise = finding{findingMessage = findingMessage finding <> "; the core could not read " <> names <> " and does not compute it"}
  where
    mentioned = Set.intersection unread (maybe Set.empty mismatchNames (failureCause failure))
    names = Text.intercalate ", " ["'" <> prettyIdentifier name <> "'" | name <- Set.toList mentioned]
    mismatchNames cause = case cause of
        TypeMismatch expected actual -> Set.union (coreDefRefs expected) (coreDefRefs actual)
        _ -> Set.empty

-- | the sentence shown to the user, with the definition that failed to lower.
renderFinding :: CoreFinding -> Text
renderFinding finding = case findingSubject finding of
    Nothing -> findingMessage finding
    Just name -> "in '" <> prettyIdentifier name <> "': " <> findingMessage finding

-- | tell whether the lowering only met a metavariable that stands for a reported goal.
isReportedGoal :: Set Int -> LowerError -> Bool
isReportedGoal goalIds failure = case failure of
    UnsupportedExpression (MetaVar meta) -> Set.member meta goalIds
    _ -> False

-- | the type error behind a failure of the validation, when one item was checked and refused.
failureCause :: ValidationError -> Maybe CoreError
failureCause failure = case failure of
    InvalidGlobalType _ cause -> Just cause
    InvalidGlobalDefinition _ cause -> Just cause
    InvalidDataType _ cause -> Just cause
    InvalidConstructorType _ _ cause -> Just cause
    InvalidPartialWitness _ cause -> Just cause
    InvalidPartialBody _ cause -> Just cause
    InvalidRunFact _ cause -> Just cause
    _ -> Nothing
