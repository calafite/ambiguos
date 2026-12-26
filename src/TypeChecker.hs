{-# LANGUAGE OverloadedStrings #-}

{-
author: Walter Linhares
created: 2026-10-31
modified: 2026-12-25
-}

module TypeChecker (
    TypeDiagnostic (..),
    Goal (..),
    Context (..),
    DataInfo (..),
    emptyContext,
    freshContext,
    checkStatement,
    checkStatements,
    instancesOverlap,
    synthesize,
    lookupContext,
    renderTypeDiagnostic,
    renderGoals,
    renderGoalsWith,
    renderGoalWith,
    caseSplitGoal,
) where

import TypeChecker.CaseSplit (caseSplitGoal)
import TypeChecker.Declarations (
    checkStatement,
    checkStatements,
    instancesOverlap,
    synthesize,
 )
import TypeChecker.Diagnostics (
    renderGoalWith,
    renderGoals,
    renderGoalsWith,
    renderTypeDiagnostic,
 )
import TypeChecker.Types (
    Context (..),
    DataInfo (..),
    Goal (..),
    TypeDiagnostic (..),
    emptyContext,
    freshContext,
    lookupContext,
 )
