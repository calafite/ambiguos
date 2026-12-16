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
    | ExpectedDataType !Term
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
    | MissingReflAlternative
    | DuplicateReflAlternative
    | ByRunNotClosed !Term
    | UnrecordedByRunFact !Term
    deriving (Eq, Show)
