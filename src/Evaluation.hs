module Evaluation
    ( Value (..)
    , Neutral (..)
    , Closure (..)
    , Environment
    , emptyEnvironment
    , unwrapGlued
    , evaluate
    , evaluateWeakHeadNormalForm
    , normalize
    , quote
    , areDefinitionallyEqual
    , executeIO
    ) where

import Evaluation.Equality (areDefinitionallyEqual)
import Evaluation.Eval (evaluate, executeIO)
import Evaluation.Quote (evaluateWeakHeadNormalForm, normalize, quote)
import Evaluation.Value (Closure (..), Environment, Neutral (..), Value (..), emptyEnvironment, unwrapGlued)
