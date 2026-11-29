module Evaluation
    ( Value (..)
    , Neutral (..)
    , Closure (..)
    , Environment
    , emptyEnvironment
    , evaluate
    , evaluateWeakHeadNormalForm
    , normalize
    , quote
    , areDefinitionallyEqual
    ) where

import Evaluation.Equality (areDefinitionallyEqual)
import Evaluation.Eval (evaluate)
import Evaluation.Quote (evaluateWeakHeadNormalForm, normalize, quote)
import Evaluation.Value (Closure (..), Environment, Neutral (..), Value (..), emptyEnvironment)
