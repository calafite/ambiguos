module Evaluation
    ( Value (..)
    , Neutral (..)
    , Closure (..)
    , Environment
    , emptyEnvironment
    , unwrapGlued
    , evaluate
    , insertWheres
    , evaluateWeakHeadNormalForm
    , normalize
    , quote
    , areDefinitionallyEqual
    , executeIO
    ) where

import Evaluation.Equality (areDefinitionallyEqual)
import Evaluation.Eval (evaluate, executeIO, insertWheres)
import Evaluation.Quote (evaluateWeakHeadNormalForm, normalize, quote)
import Evaluation.Value (Closure (..), Environment, Neutral (..), Value (..), emptyEnvironment, unwrapGlued)
