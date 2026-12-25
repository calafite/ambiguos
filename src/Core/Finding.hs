{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-25

{- | what the independent core found wrong with a checked context, and which of
those findings are disagreements with the elaborator.

every finding is a disagreement, and so an error, except the limits listed here
one by one. there are two kinds: a construct the lowering cannot read, such as a
recursive local function or a match with nested patterns, and a check that used
up its step budget. in both the core has said nothing about the program. a type
mismatch, a definition that is not shown to terminate and every other failure on
a definition the core did read say that the elaborator accepted something the
core refuses. a new kind of failure counts as a disagreement until it is listed.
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

import AST (Expression (MetaVar), Identifier, UniverseLevel (..))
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
-- words it, and whether it is a disagreement with the elaborator.
data CoreFinding = CoreFinding
    { findingSubject :: !(Maybe Identifier)
    , findingMessage :: !Text
    , findingIsDisagreement :: !Bool
    }
    deriving (Eq, Show)

-- | the finding for a failure to lower one definition, where the numbers given
-- are the metavariables that stand for goals the user was told about.
lowerFinding :: Set Int -> Maybe Identifier -> LowerError -> CoreFinding
lowerFinding goalIds subject failure =
    CoreFinding subject (explainLowerError failure) (not (lowerErrorIsLimit goalIds failure))

-- | the finding for a failure of the validation of a lowered environment.
validationFinding :: ValidationError -> CoreFinding
validationFinding failure =
    CoreFinding Nothing (explainValidationError failure) (not (validationErrorIsLimit failure))

-- | the finding for a recorded run that is not a fact, which is never a limit.
runFinding :: Text -> CoreFinding
runFinding message = CoreFinding Nothing message True

-- | the finding for a type error in one lowered expression.
coreErrorFinding :: CoreError -> CoreFinding
coreErrorFinding failure =
    CoreFinding Nothing (explainCoreError failure) (not (coreErrorIsLimit failure))

{- | adds to a mismatch the definitions in it that the core could not read, given all of those.
such a definition keeps its type and has no body in the core, so it does not compute there, and two
terms that are equal only by computing it are a mismatch. the finding still counts as it did.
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

{- | the failures of the lowering that say that it cannot read a construct.
a metavariable is a limit only when it stands for a reported goal, and a universe
only when no level variable is left in it: neither may survive the elaboration.
a constructor or a variable that does not agree with its declaration is not here.
-}
lowerErrorIsLimit :: Set Int -> LowerError -> Bool
lowerErrorIsLimit goalIds failure = case failure of
    UnsupportedExpression (MetaVar meta) -> Set.member meta goalIds
    UnsupportedExpression{} -> True
    UnsupportedUniverse level -> not (levelHasVariable level)
    UnsupportedCaseTarget{} -> True
    UnsupportedDependentCase{} -> True
    UnsupportedCaseBranch{} -> True
    UnsupportedCaseIndex{} -> True
    UnsupportedReflBranches{} -> True
    ShadowedCaseIndex{} -> True
    MissingLambdaDomain{} -> True
    MissingLetType{} -> True
    MissingCaseMotive{} -> True
    _ -> False

-- | tell whether a universe level mentions a level variable.
levelHasVariable :: UniverseLevel -> Bool
levelHasVariable level = case level of
    UVar _ -> True
    UFixed _ -> False
    UMax left right -> levelHasVariable left || levelHasVariable right
    USucc inner -> levelHasVariable inner

-- | the failures of the validation that are limits: a check of one item that used up the step budget.
validationErrorIsLimit :: ValidationError -> Bool
validationErrorIsLimit = maybe False coreErrorIsLimit . failureCause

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

-- | the one type error that is a limit: the step budget ran out before the answer was known.
coreErrorIsLimit :: CoreError -> Bool
coreErrorIsLimit failure = case failure of
    ConversionFuelExhausted -> True
    _ -> False
