-- author: Walter Linhares
-- created: 2026-12-08
-- modified: 2026-12-26
module Core.Error (CoreError (..)) where

import AST (Identifier, Literal, Visibility)
import Core.Syntax (CaseAlt, GlobalRef, Term)

data CoreError
    = UnboundBound !Int
    | UnboundGlobal !GlobalRef
    | ExpectedSort !Term
    | ExpectedPi !Term
    | VisibilityMismatch !Visibility !Visibility
    | TypeMismatch !Term !Term
    | ConversionFuelExhausted
    | LevelComparisonExhausted
    | ExpectedDataType !Term
    | PropEliminationForbidden !Identifier
    | InvalidCaseMotive !Term
    | CaseMotiveVisibility !Int !Visibility !Visibility
    | CaseMotiveDomain !Int !Term !Term
    | CaseMotiveResultNotType !CoreError
    | CaseAlternativeNotConstructor !GlobalRef
    | CaseForeignConstructor !Identifier !GlobalRef
    | UnknownCaseConstructor !Identifier !Identifier
    | DuplicateCaseAlternative !GlobalRef
    | MissingCaseAlternatives !Identifier ![GlobalRef]
    | CaseBinderCount !GlobalRef !Int !Int
    | CaseAlternativeForm !CaseAlt
    | DuplicateLiteralAlternative !Literal
    | LiteralAlternativeType !Literal !Term !Term
    | MissingDefaultAlternative !Term
    | MultipleDefaultAlternatives
    | MisplacedDefaultAlternative
    | MissingReflAlternative
    | DuplicateReflAlternative
    | ByRunNotClosed !Term
    | ByRunComputesFalse !Term
    | UnrecordedByRunFact !Term
    | NonstandardData !Identifier
    | InvalidCharacter !Int
    deriving (Eq, Show)
