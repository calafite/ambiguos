{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-26

{- | the environment that programs are run in and how interactive results are shown.

a run computes a program the way the compiler does. an identity cast moves a value
along a proof without changing it, and a proof is never evaluated: a match on a
proof takes its fields from the declaration and skips the proof, so a proof that
does not terminate cannot stop a run. the environment of the checker is never
changed, so conversion keeps a cast stuck and still reads every proof.
-}
module TypeChecker.RunEnvironment (
    runtimeEnvironment,
    resultEnvironment,
    normalizeResult,
    reachesAccessFix,
    valueHoldsFunction,
    proofConstructorTable,
) where

import AST (AccessConstant (..), BindingKey, CaseBranch (..), Clause (..), Expression (..), Guard (..), GuardedRhs (..), Identifier, Statement (..), bindingKey, quotientArity)
import qualified Data.Map.Lazy as Map
import Data.Set (Set)
import qualified Data.Set as Set
import Evaluation (evaluate, normalize, quote)
import Evaluation.Value (Environment, Neutral (..), Value (..), erasingCasts, insertVar, withProofConstructors)
import Substitution (freeVariables)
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

{- | brings an expression of the given type to the form shown in an interactive session.

a proof is normalized in the checker environment. an expression that cannot reach
accessibility recursion through its names is normalized in the runtime environment
as before. an expression that can reach it is run; if the value holds no function,
that value is shown, and otherwise the expression is normalized in the checker
environment where accessibility recursion never unfolds.
-}
normalizeResult :: Context -> Expression -> Expression -> Expression
normalizeResult context resultType expression
    | isProposition context resultType = normalize (contextEnv context) expression
    | not (reachesAccessFix context expression) = normalize (runtimeEnvironment context) expression
    | otherwise =
        let value = evaluate (runtimeEnvironment context) expression
         in if valueHoldsFunction context value
                then normalize (contextEnv context) expression
                else quote Set.empty value

{- | the environment that programs are run in.

every definition of the context is evaluated again in an environment that erases identity
casts and skips proofs, so a value moved along a proof from soundness is computed as the compiled
program computes it. constructors and primitives come from the existing runtime environment.
-}
runtimeEnvironment :: Context -> Environment
runtimeEnvironment context = environment
  where
    base = withProofConstructors (proofConstructorTable context) (erasingCasts (contextRuntimeEnv context))
    environment = foldr bind base (Map.toList (contextValues context))
    -- | evaluates one definition in the finished environment, which ties the knot for recursive definitions.
    bind (name, body)
        | isSelfReference name body = id
        | otherwise = insertVar name (evaluate environment body)

-- | tells whether an expression mentions accessibility recursion directly or through a global or alias.
reachesAccessFix :: Context -> Expression -> Bool
reachesAccessFix context expression =
    exprContainsAccessFix expression || any reaches (Set.toList (freeVariables expression))
  where
    globals = accessFixGlobals context
    reaches name = Set.member (bindingKey name) globals || Set.member (bindingKey (resolveAlias context name)) globals

{- | computes the set of global binding keys that can reach accessibility recursion
through direct mentions, global dependencies, or aliases in linear time.
-}
accessFixGlobals :: Context -> Set BindingKey
accessFixGlobals context = Set.map bindingKey (walk Set.empty direct)
  where
    values = Map.toList (contextValues context)
    direct = [name | (name, body) <- values, exprContainsAccessFix body]
    reverseEdges =
        Map.fromListWith
            (++)
            ( [ (dep, [name])
              | (name, body) <- values
              , rawDep <- Set.toList (freeVariables body)
              , dep <- aliasTargets rawDep
              ]
                ++ [(target, [alias]) | (alias, target) <- Map.toList (contextAliases context)]
            )
    aliasTargets name = let canonical = resolveAlias context name in if canonical == name then [name] else [name, canonical]
    walk visited [] = visited
    walk visited (name : rest)
        | Set.member name visited = walk visited rest
        | otherwise = walk (Set.insert name visited) (Map.findWithDefault [] name reverseEdges ++ rest)

{- | tells whether a runtime value contains a function, a partly applied constant,
or a stuck term. data constructors and declared datatype applications are walked
recursively without entering closures.
-}
valueHoldsFunction :: Context -> Value -> Bool
valueHoldsFunction context value = case value of
    VUniverse _ -> False
    VVoidType -> False
    VPrimType _ -> False
    VLit _ -> False
    VCon _ args -> any (valueHoldsFunction context . snd) args
    VId typeA left right -> any (valueHoldsFunction context) [typeA, left, right]
    VRefl typeA point -> any (valueHoldsFunction context) [typeA, point]
    VPrimQuotient constant args -> length args < quotientArity constant || any (valueHoldsFunction context) args
    VNeutral neutral -> not (neutralIsDatatype context neutral)
    VGlued NLocal{} _ -> True
    VGlued _ unfolded -> valueHoldsFunction context unfolded
    _ -> True

-- | tells whether a neutral term is only a declared datatype or record applied to data arguments.
neutralIsDatatype :: Context -> Neutral -> Bool
neutralIsDatatype context neutral = case neutral of
    NVar name ->
        let canonical = resolveAlias context name
         in Map.member canonical (contextData context) || Map.member canonical (contextRecords context)
    NApp function _ argument ->
        neutralIsDatatype context function && not (valueHoldsFunction context argument)
    _ -> False

-- | tells whether an expression directly mentions the accessibility recursor.
exprContainsAccessFix :: Expression -> Bool
exprContainsAccessFix expr = case expr of
    Access AccessFix -> True
    Lambda _ _ mType body -> maybe False exprContainsAccessFix mType || exprContainsAccessFix body
    Application _ fn arg -> exprContainsAccessFix fn || exprContainsAccessFix arg
    Pi _ _ dom codom -> exprContainsAccessFix dom || exprContainsAccessFix codom
    Let _ mType defExpr body ->
        maybe False exprContainsAccessFix mType || exprContainsAccessFix defExpr || exprContainsAccessFix body
    Case target mMotive branches ->
        exprContainsAccessFix target || maybe False (exprContainsAccessFix . snd) mMotive || any branchContainsAccessFix branches
    Annotation term ty -> exprContainsAccessFix term || exprContainsAccessFix ty
    ByRun inner -> exprContainsAccessFix inner
    Located _ inner -> exprContainsAccessFix inner
    Projection term _ -> exprContainsAccessFix term
    RecordLiteral _ fields -> any (exprContainsAccessFix . snd) fields
    Tuple elems -> any exprContainsAccessFix elems
    _ -> False

-- | tells whether a case branch directly mentions the accessibility recursor.
branchContainsAccessFix :: CaseBranch -> Bool
branchContainsAccessFix (CaseBranch _ rhss wheres) =
    any rhsContainsAccessFix rhss || any stmtContainsAccessFix wheres
  where
    rhsContainsAccessFix (GuardedRhs guards body) = any guardContainsAccessFix guards || exprContainsAccessFix body
    guardContainsAccessFix (BoolGuard cond) = exprContainsAccessFix cond
    guardContainsAccessFix (PatGuard _ gExpr) = exprContainsAccessFix gExpr
    stmtContainsAccessFix stmt = case stmt of
        TypeSignature _ ty -> exprContainsAccessFix ty
        Definition _ _ mType expr -> maybe False exprContainsAccessFix mType || exprContainsAccessFix expr
        FunctionClause (Clause _ _ cRhss cWheres) -> any rhsContainsAccessFix cRhss || any stmtContainsAccessFix cWheres
        FunctionDefinition _ _ mType clauses ->
            maybe False exprContainsAccessFix mType || any (\(Clause _ _ cRhss cWheres) -> any rhsContainsAccessFix cRhss || any stmtContainsAccessFix cWheres) clauses
        Evaluation expr -> exprContainsAccessFix expr
        _ -> False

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
