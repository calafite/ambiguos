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
    ) where

import TypeChecker.Declarations
    ( checkStatement
    , checkStatements
    , synthesize
    )
import TypeChecker.Diagnostics
    ( renderGoals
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
