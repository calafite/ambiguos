{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-24

{- | what the independent core found wrong with a checked context, and which of
those findings are disagreements with the elaborator.

the core cannot read every program the elaborator accepts: a recursive local
function, a match that omits an impossible constructor of an indexed family and
a few more are limits of the lowering, not mistakes. a finding that only reports
such a limit must not stop a program that uses none of the features the core
exists to protect. a finding of any other kind says that the elaborator accepted
something the core refuses, and always counts.
-}
module Core.Finding (
    CoreFinding (..),
    lowerFinding,
    validationFinding,
    coreErrorFinding,
    renderFinding,
    eraseLevels,
) where

import AST (Expression (MetaVar), Identifier, UniverseLevel (..), typeRank)
import Core.Error (CoreError (..))
import Core.Explain (explainCoreError, explainLowerError, explainValidationError)
import Core.Lower (LowerError (..))
import Core.Syntax (Term (..), alternativeBody, withAlternativeBody)
import Core.Validate (ValidationError (..))
import Data.Set (Set)
import qualified Data.Set as Set
import Data.Text (Text)
import Pretty (prettyIdentifier)

-- | one failure of the core: the definition it belongs to, the sentence that
-- words it, and whether it is a disagreement with the elaborator.
data CoreFinding = CoreFinding
    { findingSubject :: !(Maybe Identifier)
    , findingMessage :: !Text
    , findingIsDisagreement :: !Bool
    }
    deriving (Eq, Show)

-- | the finding for a failure to lower one definition. only an unsolved
-- metavariable or level that reached the lowering is a disagreement, and a
-- metavariable that stands for a goal the user was told about is not one.
lowerFinding :: Set Int -> Maybe Identifier -> LowerError -> CoreFinding
lowerFinding goalIds subject failure =
    CoreFinding subject (explainLowerError failure) (lowerErrorIsDisagreement goalIds failure)

-- | the finding for a failure of the validation of a lowered environment.
validationFinding :: ValidationError -> CoreFinding
validationFinding failure =
    CoreFinding Nothing (explainValidationError failure) (validationErrorIsDisagreement failure)

-- | the finding for a type error in one lowered expression.
coreErrorFinding :: CoreError -> CoreFinding
coreErrorFinding failure =
    CoreFinding Nothing (explainCoreError failure) (coreErrorIsDisagreement failure)

-- | the sentence shown to the user, with the definition that failed to lower.
renderFinding :: CoreFinding -> Text
renderFinding finding = case findingSubject finding of
    Nothing -> findingMessage finding
    Just name -> "in '" <> prettyIdentifier name <> "': " <> findingMessage finding

-- | an unsolved metavariable that is not a reported goal, or a level variable,
-- that reached the lowering.
lowerErrorIsDisagreement :: Set Int -> LowerError -> Bool
lowerErrorIsDisagreement goalIds failure = case failure of
    UnsupportedExpression (MetaVar meta) -> Set.notMember meta goalIds
    UnsupportedUniverse level -> levelHasVariable level
    _ -> False

-- | tell whether a universe level mentions a level variable.
levelHasVariable :: UniverseLevel -> Bool
levelHasVariable level = case level of
    UVar _ -> True
    UFixed _ -> False
    UMax left right -> levelHasVariable left || levelHasVariable right
    USucc inner -> levelHasVariable inner

{- | the failures that are disagreements: a name clash, a constructor field in a
larger universe than its datatype, a datatype that is not strictly positive or
that occurs in its own kind or in the arguments of a constructor's result, and a
type error that is only a mismatch of universe levels.
-}
validationErrorIsDisagreement :: ValidationError -> Bool
validationErrorIsDisagreement failure = case failure of
    DuplicateGlobalName{} -> True
    ConstructorInMultipleData{} -> True
    DefinitionOfDataConstant{} -> True
    ConstructorFieldUniverseTooLarge{} -> True
    NonStrictlyPositive{} -> True
    DatatypeInResultArgument{} -> True
    DatatypeInOwnKind{} -> True
    InvalidGlobalType _ inner -> coreErrorIsDisagreement inner
    InvalidGlobalDefinition _ inner -> coreErrorIsDisagreement inner
    InvalidDataType _ inner -> coreErrorIsDisagreement inner
    InvalidConstructorType _ _ inner -> coreErrorIsDisagreement inner
    InvalidPartialWitness _ inner -> coreErrorIsDisagreement inner
    InvalidPartialBody _ inner -> coreErrorIsDisagreement inner
    InvalidRunFact _ inner -> coreErrorIsDisagreement inner
    _ -> False

-- | a type mismatch is a disagreement about universes when the two types are
-- the same once every universe level is erased.
coreErrorIsDisagreement :: CoreError -> Bool
coreErrorIsDisagreement failure = case failure of
    TypeMismatch expected actual -> expected /= actual && eraseLevels expected == eraseLevels actual
    _ -> False

{- | replace every numeric sort by the lowest type universe, so that two terms
that differ only in universe levels compare equal. the proposition sort is kept
apart, since it is not a level of the type universes.
-}
eraseLevels :: Term -> Term
eraseLevels term = case term of
    Sort _ -> Sort typeRank
    Lambda visibility domain body -> Lambda visibility (eraseLevels domain) (eraseLevels body)
    Application visibility function argument -> Application visibility (eraseLevels function) (eraseLevels argument)
    Pi visibility domain codomain -> Pi visibility (eraseLevels domain) (eraseLevels codomain)
    Let ty value body -> Let (eraseLevels ty) (eraseLevels value) (eraseLevels body)
    ByRun inner -> ByRun (eraseLevels inner)
    Case scrutinee motive alternatives ->
        Case (eraseLevels scrutinee) (eraseLevels motive) (map (\alternative -> withAlternativeBody alternative (eraseLevels (alternativeBody alternative))) alternatives)
    other -> other
