{-# LANGUAGE OverloadedStrings #-}

module TypeChecker
    ( TypeDiagnostic (..)
    , Goal (..)
    , Context (..)
    , DataInfo (..)
    , emptyContext
    , checkStatement
    , checkStatements
    , synthesize
    , lookupContext
    , renderTypeDiagnostic
    , renderGoals
    , renderGoalsWith
    , renderGoalWith
    , caseSplitGoal
    ) where

import TypeChecker.CaseSplit (caseSplitGoal)
import TypeChecker.Declarations
    ( checkStatement
    , checkStatements
    , synthesize
    )
import TypeChecker.Diagnostics
    ( renderGoalWith
    , renderGoals
    , renderGoalsWith
    , renderTypeDiagnostic
    )
import TypeChecker.Types
    ( Context (..)
    , DataInfo (..)
    , Goal (..)
    , TypeDiagnostic (..)
    , emptyContext
    , lookupContext
    )
