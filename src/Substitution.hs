{-
author: Walter Linhares
created: 2026-10-31
modified: 2026-12-25
-}

module Substitution (
    freeVariables,
    freeVariablesRhs,
    freeVariablesStmt,
    freshIdentifier,
    freshLocalIdentifier,
    freshLocalIdentifiers,
    patternBindings,
    statementBindings,
    substitute,
    substituteAll,
    substituteBranch,
    substituteClause,
    alphaEquivalent,
) where

import Substitution.AlphaEquivalence (alphaEquivalent)
import Substitution.FreeVariables (freeVariables, freeVariablesRhs, freeVariablesStmt, freshIdentifier, freshLocalIdentifier, freshLocalIdentifiers, patternBindings, statementBindings)
import Substitution.Substitute (substitute, substituteAll, substituteBranch, substituteClause)
