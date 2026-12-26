{-
author: Walter Linhares
created: 2026-10-31
modified: 2026-12-24
-}

module Evaluation (
    Value (..),
    Neutral (..),
    Closure (..),
    Environment,
    emptyEnvironment,
    environmentEntries,
    environmentNames,
    environmentFromList,
    environmentLookup,
    environmentUnion,
    insertVar,
    deleteVar,
    unwrapGlued,
    evaluate,
    insertWheres,
    evaluateWeakHeadNormalForm,
    normalize,
    quote,
    areConvertible,
    areDefinitionallyEqual,
    executeIO,
) where

import Evaluation.Equality (areConvertible, areDefinitionallyEqual)
import Evaluation.Eval (evaluate, executeIO, insertWheres)
import Evaluation.Quote (evaluateWeakHeadNormalForm, normalize, quote)
import Evaluation.Value (Closure (..), Environment, Neutral (..), Value (..), deleteVar, emptyEnvironment, environmentEntries, environmentFromList, environmentLookup, environmentNames, environmentUnion, insertVar, unwrapGlued)
