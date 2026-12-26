{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-26

{- | elaborator side of the proposition elimination rule.

these helpers ask the independent core for its verdict and turn the answer into
a readable type diagnostic. they never decide the rule themselves, and a core
or lowering failure is reported as an error instead of being ignored. they use
the lenient case environment, because the context of a definition under
elaboration may hold unsolved metavariables; the core gate checks the finished
context.
-}
module TypeChecker.PropGuard (
    guardPropElimination,
    inspectsConstructors,
    verifyPropCase,
) where

import AST (CaseBranch (..), Expression (..), Identifier (..), Pattern (..))
import qualified Core.Check as Core
import Core.Check.Case (CaseOps (..), validatePropElimination)
import qualified Core.Error as CoreError
import Core.Explain (explainCoreError, explainLowerError)
import Core.Lower (lowerCaseEnvironment, lowerCheckedTermWithType, lowerContextTerm)
import Core.Syntax (GlobalEnv)
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import TypeChecker.Meta (orderedMetaIds, zonk)
import TypeChecker.Meta (stripLocated)
import TypeChecker.Types (Context (..), DataInfo (..), Elab, TypeError (..), resolveAlias, throwError)

{- | reject elimination of a proposition into a type.

the kernel rule allows an empty proposition, or one with a single constructor
whose fields are proofs or indices. the check reads only the declaration, so it
holds no matter how the case was written. fails with a diagnostic naming the
proposition, or with a core failure when the declarations cannot be lowered.
-}
guardPropElimination :: Context -> Identifier -> Elab ()
guardPropElimination context dataName = do
    coreEnvironment <- caseEnvironment context [] []
    case validatePropElimination (caseOperations coreEnvironment) coreEnvironment [] dataName of
        Left coreError -> reportCoreError coreError
        Right () -> pure ()

{- | tell whether a case expression looks at constructors of its scrutinee.

a branch that is a wildcard, or a variable that is not a constructor name, does
not look at anything, so a case made only of such branches does not eliminate
the scrutinee and is allowed on a proposition whatever its result is. any other
pattern, and any expression that is not a case, answers yes so the elimination
rule stays in force.
-}
inspectsConstructors :: Context -> Expression -> Bool
inspectsConstructors context expression = case stripLocated expression of
    Case _ _ branches -> any (inspecting . branchPattern) branches
    _ -> True
  where
    inspecting pattern = case pattern of
        PatWild -> False
        PatVar name -> isConstructorName context name
        PatAs _ inner -> inspecting inner
        _ -> True

-- | tell whether a name is a constructor of any datatype in scope.
isConstructorName :: Context -> Identifier -> Bool
isConstructorName context name = any ownsName (Map.elems (contextData context))
  where
    resolved = resolveAlias context name
    ownsName info = resolved `elem` map fst (dataConstructors info)

{- | check a case expression with the core once everything it mentions is solved.

metavariables still unsolved in the case, its expected type or the local types
mean the expression is not final, so the check is left to the core gate that
runs on the finished definition. otherwise every local is lowered first, and a
failure at any step is reported. fails with the readable elimination diagnostic
or the raw core failure.
-}
verifyPropCase :: Context -> Expression -> Expression -> Elab ()
verifyPropCase context expected caseExpression = do
    solvedCase <- zonk caseExpression
    solvedExpected <- zonk expected
    solvedLocals <- traverse (zonkLocal context) locals
    let unsolved = any (not . null . orderedMetaIds) (solvedCase : solvedExpected : map snd solvedLocals)
    if unsolved
        then pure ()
        else verifySolved (withLocalTypes solvedLocals context) solvedExpected solvedCase
  where
    locals = contextLocals context

-- | read one local binder with its type fully solved.
zonkLocal :: Context -> Identifier -> Elab (Identifier, Expression)
zonkLocal context name = case Map.lookup name (contextTypes context) of
    Nothing -> coreFailure ("missing local type for '" <> unIdentifier name <> "'")
    Just localType -> do
        solvedType <- zonk localType
        pure (name, solvedType)

-- | replace the types of local binders in a context.
withLocalTypes :: [(Identifier, Expression)] -> Context -> Context
withLocalTypes solvedLocals context = context{contextTypes = Map.union (Map.fromList solvedLocals) (contextTypes context)}

-- | lower and infer a case that contains no unsolved metavariables.
verifySolved :: Context -> Expression -> Expression -> Elab ()
verifySolved context expected caseExpression = do
    let (motiveTypes, scrutineeTerms) = case caseExpression of
            Case scrutinee motive _ ->
                let typeRoots = case motive of
                        Nothing -> []
                        Just (_, motiveType) -> [motiveType]
                 in (typeRoots, [scrutinee])
            _ -> ([], [caseExpression])
    coreEnvironment <- caseEnvironment context (expected : motiveTypes) scrutineeTerms
    coreLocals <- either coreFailure pure (traverse lowerLocal (zip [0 :: Int ..] locals))
    coreTerm <- either (coreFailure . explainLowerError) pure (lowerCheckedTermWithType context locals (Just expected) caseExpression)
    case Core.infer coreEnvironment coreLocals coreTerm of
        Right _ -> pure ()
        Left coreError -> reportCoreError coreError
  where
    locals = contextLocals context
    lowerLocal (position, name) = case Map.lookup name (contextTypes context) of
        Nothing -> Left ("missing local type for '" <> unIdentifier name <> "'")
        Just localType -> either (Left . explainLowerError) Right (lowerContextTerm context (drop (position + 1) locals) localType)

-- | build the lenient core environment for a case, failing closed on adapter errors.
caseEnvironment :: Context -> [Expression] -> [Expression] -> Elab GlobalEnv
caseEnvironment context typeTerms scrutineeTerms =
    either (coreFailure . explainLowerError) pure (lowerCaseEnvironment context (contextLocals context) typeTerms scrutineeTerms)

-- | the core operations the case rules need, over one environment.
caseOperations :: GlobalEnv -> CaseOps
caseOperations coreEnvironment =
    CaseOps
        { caseInfer = Core.infer coreEnvironment
        , caseCheck = Core.check coreEnvironment
        , caseWhnf = Core.whnfIn coreEnvironment
        , caseConvertible = Core.convertibleIn coreEnvironment
        }

-- | turn a core error into the elimination diagnostic or a generic core failure.
reportCoreError :: CoreError.CoreError -> Elab a
reportCoreError coreError = case coreError of
    CoreError.PropEliminationForbidden forbiddenName ->
        throwError (UniverseInconsistency ("cannot eliminate proposition '" <> unIdentifier forbiddenName <> "' into Type"))
    _ -> coreFailure (explainCoreError coreError)

-- | report a failure of the lowering adapter or the core as a universe diagnostic.
coreFailure :: Text -> Elab a
coreFailure message = throwError (UniverseInconsistency ("Core rejected proposition case: " <> message))

