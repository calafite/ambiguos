{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-26

{- | the environment that programs are run in.

a run computes a program the way the compiler does. an identity cast moves a value
along a proof without changing it, and a proof is never evaluated: a match on a
proof takes its fields from the declaration and skips the proof, so a proof that
does not terminate cannot stop a run. the environment of the checker is never
changed, so conversion keeps a cast stuck and still reads every proof.
-}
module TypeChecker.RunEnvironment (
    runtimeEnvironment,
    resultEnvironment,
    proofConstructorTable,
) where

import AST (BindingKey, Expression (..), Identifier, bindingKey)
import qualified Data.Map.Lazy as Map
import Data.Set (Set)
import qualified Data.Set as Set
import Evaluation (evaluate)
import Evaluation.Value (Environment, erasingCasts, exprContainsAccessFix, expressionMentions, insertGlobal, withAccessFixGlobals, withProofConstructors)
import TypeChecker.Irrelevance (isProposition)
import TypeChecker.ProofErasure (soleProofConstructors)
import TypeChecker.Types (Context (..), resolveAlias)

{- | the environment in which an expression of the given type is brought to the form that is shown.

data is run as a program is. a proof is never run, since it holds nothing to compute and running it
may never end: it is shown as the checker sees it, where a cast along a proof stays as written.
-}
resultEnvironment :: Context -> Expression -> Environment
resultEnvironment context resultType
    | isProposition context resultType = contextEnv context
    | otherwise = runtimeEnvironment context

{- | the environment that programs are run in.

every definition of the context is evaluated again in an environment that erases identity
casts and skips proofs, so a value moved along a proof from soundness is computed as the compiled
program computes it. constructors and primitives come from the existing runtime environment.
-}
runtimeEnvironment :: Context -> Environment
runtimeEnvironment context = environment
  where
    base =
        withAccessFixGlobals
            (accessFixGlobals context)
            (withProofConstructors (proofConstructorTable context) (erasingCasts (contextRuntimeEnv context)))
    environment = foldr bind base (Map.toList (contextValues context))
    -- | evaluates one definition in the finished environment, which ties the knot for recursive definitions.
    bind (name, body)
        | isSelfReference name body = id
        | otherwise = insertGlobal name (evaluate environment body)

{- | computes the set of global binding keys that can reach accessibility
recursion through direct mentions, global dependencies, or aliases.
the search visits each global at most once so its cost is linear in the size
of the context definitions, and laziness avoids running it unless a function
is printed.
-}
accessFixGlobals :: Context -> Set BindingKey
accessFixGlobals context = Set.map bindingKey reachable
  where
    values = Map.toList (contextValues context)
    direct = [name | (name, body) <- values, exprContainsAccessFix body]
    reverseEdges =
        Map.fromListWith
            (++)
            ( [ (dep, [name])
              | (name, body) <- values
              , rawDep <- Set.toList (expressionMentions body)
              , dep <- aliasTargets rawDep
              ]
                ++ [ (target, [alias])
                   | (alias, target) <- Map.toList (contextAliases context)
                   ]
            )
    aliasTargets name =
        let canonical = resolveAlias context name
         in if canonical == name then [name] else [name, canonical]
    reachable = walk Set.empty direct
    walk visited [] = visited
    walk visited (name : rest)
        | Set.member name visited = walk visited rest
        | otherwise =
            let dependents = Map.findWithDefault [] name reverseEdges
             in walk (Set.insert name visited) (dependents ++ rest)

{- | the proof constructors a run reads from their declaration, with their number of fields.
a qualified alias of a constructor is resolved to the constructor itself before a program is run, so
the table needs no entry for an alias.
-}
proofConstructorTable :: Context -> Map.Map Identifier Int
proofConstructorTable = Map.map length . soleProofConstructors

-- | tells whether a definition is only its own name, as constructors are, so it has no body to evaluate.
isSelfReference :: Identifier -> Expression -> Bool
isSelfReference name body = case body of
    Located _ inner -> isSelfReference name inner
    Variable other -> other == name
    _ -> False
