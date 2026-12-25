{-
author: Walter Linhares
created: 2026-10-31
modified: 2026-12-25
-}

module Substitution (
    freeVariables,
    freshIdentifier,
    freshLocalIdentifier,
    patternBindings,
    statementBindings,
    substitute,
    substituteAll,
    substituteBranch,
    substituteClause,
    alphaEquivalent,
) where

import Substitution.AlphaEquivalence (alphaEquivalent)
import Substitution.FreeVariables (freeVariables, freshIdentifier, freshLocalIdentifier, patternBindings, statementBindings)
import Substitution.Substitute (substitute, substituteAll, substituteBranch, substituteClause)
