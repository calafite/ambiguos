{-# LANGUAGE DeriveFunctor #-}
{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-11-16
-- modified: 2026-12-26

module TypeChecker.PatternCheck (
    checkCaseBranches,
    hasNumericClausePatterns,
    inferClauseType,
    normalizeClausePatterns,
    isConNonAbsurd,
    isIdentityReflPossible,
    IndexUnifyResult (..),
    unifyDependentIndices,
) where

import AST (
    CaseBranch (..),
    Clause (..),
    Expression (..),
    Guard (..),
    GuardedRhs (..),
    Identifier (..),
    Literal (..),
    Pattern (..),
    PrimType (..),
    QuotientConstant (..),
    Statement (..),
    UniverseLevel (..),
    Visibility (..),
    explicitPatterns,
    hiddenPatternNames,
 )
import Control.Monad (filterM, foldM, join, replicateM)
import Control.Monad.State.Strict (get, put)
import qualified Data.List as List
import qualified Data.Map.Strict as Map
import Data.Maybe (listToMaybe)
import qualified Data.Set as Set
import qualified Data.Text as Text
import Data.Tuple (swap)
import Evaluation (Environment, Neutral (..), Value (..), evaluate, insertWheres, unwrapGlued)
import Evaluation.Value (insertVar)
import FloatLiteral (floatFromNumber)
import LiteralSemantics (literalPatternsOverlap)
import PatternMatch (normalizePattern)
import Pretty (prettyPrimType)
import SourceResolution (renameBranchBinders)
import Substitution (alphaEquivalent, freeVariables, patternBindings, statementBindings, substitute, substituteBranch)
import TypeChecker.Irrelevance (isPropConstructor, isProposition)
import TypeChecker.Meta (freshMeta, freshNamedMeta, orderedMetaIds, stripLocated, unfoldApp, zonk)
import TypeChecker.Types (
    Context (..),
    DataInfo (..),
    Elab,
    TypeError (..),
    catchElab,
    definitionallyEqual,
    enterBinder,
    extendContextDefinition,
    extendContextType,
    freshLocal,
    resolveAlias,
    throwError,
    typeConstructorContext,
    weakHeadNormalType,
 )
import TypeChecker.Unify (interchangeableProofs, unify)
import TypeChecker.Universe (freshUnivVar)

checkCaseBranches ::
    (Context -> Expression -> Elab (Expression, Expression)) ->
    (Context -> Expression -> Expression -> Elab Expression) ->
    (Context -> [Statement] -> Elab (Context, [Statement])) ->
    Context ->
    Expression ->
    Expression ->
    Expression ->
    Maybe (Identifier, Expression) ->
    [CaseBranch] ->
    Elab [CaseBranch]
checkCaseBranches synthesizeElab' checkElab' checkWheres' context elabTarget whnfTargetType expType mMotive sourceBranches = do
    branches <- traverse (enterBranch context . resolveBranchAliases context) sourceBranches
    zonkedTargetType <- zonk whnfTargetType
    inferredTargetType <- inferMetaTargetType context zonkedTargetType branches
    let targetType = weakHeadNormalType context inferredTargetType
    reachableBranches context <$> case targetType of
        PrimType pt -> checkPrimitiveCaseBranches synthesizeElab' checkElab' checkWheres' context elabTarget pt expType mMotive branches
        _
            | (Identity, [(_, typeA), (_, lhs), (_, rhs)]) <- unfoldApp targetType ->
                checkIdentityCaseBranches synthesizeElab' checkElab' checkWheres' context elabTarget targetType typeA lhs rhs expType mMotive branches
            | (Quotient QuotientType, _) <- unfoldApp targetType ->
                checkClassCaseBranches synthesizeElab' checkElab' checkWheres' context elabTarget targetType expType mMotive branches
            | otherwise ->
                checkDataCaseBranches synthesizeElab' checkElab' checkWheres' context elabTarget targetType expType mMotive branches

-- | builds an inferred telescope so every clause pattern can be typed before compilation.
inferClauseType :: Context -> [Clause] -> Elab Expression
inferClauseType context clauses = do
    level <- freshUnivVar
    let arity = maximum (0 : map (length . clausePats) clauses)
        argumentNames = map (inferredArgumentName clauses) [0 .. arity - 1]
        typeKind = Universe (UVar level)
    argumentTypes <- replicateM arity (freshMeta context typeKind)
    resultType <- freshMeta context typeKind
    pure (buildClauseTelescope (zip argumentNames argumentTypes) resultType)

-- | selects the source variable for one inferred argument when available.
inferredArgumentName :: [Clause] -> Int -> Identifier
inferredArgumentName clauses index = case [name | clause <- clauses, PatVar name <- take 1 (drop index (clausePats clause))] of
    name : _ -> name
    [] -> Identifier ("_arg" <> Text.pack (show index))

-- | builds explicit function binders around the inferred result type.
buildClauseTelescope :: [(Identifier, Expression)] -> Expression -> Expression
buildClauseTelescope [] resultType = resultType
buildClauseTelescope ((argument, argumentType) : rest) resultType =
    Pi Explicit argument argumentType (buildClauseTelescope rest resultType)

-- | reports whether a clause matrix contains literals whose type affects equality.
hasNumericClausePatterns :: [Clause] -> Bool
hasNumericClausePatterns clauses = any (any patternHasNumericLiteral . clausePats) clauses

{- | gives each function-clause pattern its column type before matrix compilation.
nested patterns use the same checker as case branches, so integers in float columns round first.
guards without local where bindings receive that same treatment before their cases are made.
-}
normalizeClausePatterns ::
    (Context -> Expression -> Elab (Expression, Expression)) ->
    Context ->
    Expression ->
    [Clause] ->
    Elab [Clause]
normalizeClausePatterns synthesizeElab' context functionType clauses
    | hasNumericClausePatterns clauses =
        traverse (normalizeClause synthesizeElab' context functionType) clauses
    | otherwise = pure clauses

-- | detects the integer and float literals whose equality depends on their column type.
patternHasNumericLiteral :: Pattern -> Bool
patternHasNumericLiteral pattern = case pattern of
    PatLit (LitInt _) -> True
    PatLit (LitFloat _) -> True
    PatAs _ nested -> patternHasNumericLiteral nested
    PatCon _ children -> any patternHasNumericLiteral children
    PatTuple children -> any patternHasNumericLiteral children
    PatList children -> any patternHasNumericLiteral children
    _ -> False

-- | checks one clause's patterns and any guards whose local context is already available.
normalizeClause ::
    (Context -> Expression -> Elab (Expression, Expression)) ->
    Context ->
    Expression ->
    Clause ->
    Elab Clause
normalizeClause synthesizeElab' context functionType clause = do
    let resolvedClause = resolveClauseAliases context clause
    (patternContext, patterns) <- normalizePatternColumns context functionType (clausePats resolvedClause)
    rhss <-
        if null (clauseWhere resolvedClause)
            then traverse (normalizeClauseRhs synthesizeElab' patternContext) (clauseRhss resolvedClause)
            else pure (clauseRhss resolvedClause)
    pure resolvedClause{clausePats = patterns, clauseRhss = rhss}

-- | resolves constructor aliases while retaining the separate argument patterns.
resolveClauseAliases :: Context -> Clause -> Clause
resolveClauseAliases context clause =
    clause
        { clausePats = map (resolvePatternAliases context) (clausePats clause)
        , clauseRhss = map resolveRhsAliases (clauseRhss clause)
        }
  where
    -- \| resolves constructor names in one guarded right-hand side.
    resolveRhsAliases (GuardedRhs guards body) = GuardedRhs (map resolveGuardAlias guards) body

    -- \| resolves the constructor in one pattern guard.
    resolveGuardAlias (PatGuard pattern expression) = PatGuard (resolvePatternAliases context pattern) expression
    resolveGuardAlias other = other

-- | walks the function telescope in order and assigns the type of each explicit column.
normalizePatternColumns :: Context -> Expression -> [Pattern] -> Elab (Context, [Pattern])
normalizePatternColumns context _ [] = pure (context, [])
normalizePatternColumns context functionType patterns = do
    zonkedType <- zonk functionType
    case weakHeadNormalType context zonkedType of
        Pi visibility parameter domain codomain
            | visibility /= Explicit ->
                normalizePatternColumns (extendContextType parameter domain context) codomain patterns
            | pattern : rest <- patterns -> do
                inferredDomain <- inferMetaTargetType context domain [CaseBranch (inferencePattern pattern) [] []]
                (patternContext, _, normalizedPattern) <- bindNestedPattern context pattern inferredDomain
                let nextContext = extendContextType parameter inferredDomain patternContext
                (finalContext, checkedRest) <- normalizePatternColumns nextContext codomain rest
                pure (finalContext, normalizedPattern : checkedRest)
        _ -> pure (context, patterns)

-- | normalizes pattern guards in sequence, extending scope after each successful pattern.
normalizeClauseRhs ::
    (Context -> Expression -> Elab (Expression, Expression)) ->
    Context ->
    GuardedRhs ->
    Elab GuardedRhs
normalizeClauseRhs synthesizeElab' context (GuardedRhs guards body) = do
    (checkedGuards, _) <- foldM (normalizeClauseGuard synthesizeElab') ([], context) guards
    pure (GuardedRhs checkedGuards body)

-- | gives a pattern guard the type of its expression before compiling it to a case.
normalizeClauseGuard ::
    (Context -> Expression -> Elab (Expression, Expression)) ->
    ([Guard], Context) ->
    Guard ->
    Elab ([Guard], Context)
normalizeClauseGuard _ (guards, context) guard@(BoolGuard _) = pure (guards ++ [guard], context)
normalizeClauseGuard synthesizeElab' (guards, context) (PatGuard pattern expression) = do
    (_, patternType) <- synthesizeElab' context expression
    (patternContext, _, normalizedPattern) <- bindNestedPattern context pattern patternType
    pure (guards ++ [PatGuard normalizedPattern expression], patternContext)

{- | leaves out every checked branch that can never run, because an earlier one fits whenever it does.
the first branch that fits is the one that counts, so such a branch says nothing about the match. every
later reader, the core and the compiler among them, then finds a default only at the end and one branch
for each constructor and literal.
-}
reachableBranches :: Context -> [CaseBranch] -> [CaseBranch]
reachableBranches context = map fst . List.foldl' keep []
  where
    keep earlier branch
        | or [hides context (branchPattern shown) (branchPattern branch) | (shown, True) <- earlier] = earlier
        | otherwise = earlier ++ [(branch, hasUnconditionalRhs context branch)]

-- | tell whether a pattern fits every value that another one fits.
hides :: Context -> Pattern -> Pattern -> Bool
hides context earlier later
    | isIrrefutableInContext context earlier = True
    | otherwise = case (withoutName earlier, withoutName later) of
        (PatCon constructor fields, PatCon other _) -> constructor == other && all (isIrrefutableInContext context) fields
        (PatLit literal, PatLit other) -> literalPatternsOverlap literal other
        _ -> False
  where
    withoutName pattern = case pattern of
        PatAs _ inner -> withoutName inner
        _ -> pattern

{- | leaves out the wildcards that stand after branches which fit every value, given as a test on the
branches before. the compiler of clauses ends a match with such a wildcard, and its body is a goal that
nobody has to solve, so it is left out before it is checked.
-}
withoutIdleWildcards :: ([CaseBranch] -> Bool) -> [CaseBranch] -> [CaseBranch]
withoutIdleWildcards fitsAll = List.foldl' keep []
  where
    keep earlier branch = case branchPattern branch of
        PatWild | fitsAll earlier -> earlier
        _ -> earlier ++ [branch]

{- | brings every variable that a branch binds into scope under a number of its own.
these are the variables of its pattern, those of the patterns of its guards, and its local
definitions. all are entered before any type is read, so the fields that a pattern leaves out, which
get their numbers later, differ from all of them.
-}
enterBranch :: Context -> CaseBranch -> Elab CaseBranch
enterBranch context branch = do
    entered <- traverse enterName (List.nub (branchBindings branch))
    let renamed = Map.fromList [(name, new) | (name, new) <- entered, name /= new]
    pure (if Map.null renamed then branch else renameBranchBinders renamed branch)
  where
    enterName name = (,) name <$> enterBinder context name []

-- | the variables that a branch binds for its own guards, bodies and local definitions.
branchBindings :: CaseBranch -> [Identifier]
branchBindings (CaseBranch pattern rhss wheres) =
    patternBindings pattern
        ++ concat [patternBindings guardPattern | GuardedRhs guards _ <- rhss, PatGuard guardPattern _ <- guards]
        ++ concatMap statementBindings wheres

{- | constructors are matched by their canonical name at run time, so a
qualified constructor in a pattern is replaced by its canonical name before
the branches are checked.
-}
resolveBranchAliases :: Context -> CaseBranch -> CaseBranch
resolveBranchAliases context (CaseBranch pattern rhss wheres) =
    CaseBranch (resolvePatternAliases context pattern) (map resolveRhs rhss) wheres
  where
    resolveRhs (GuardedRhs guards body) = GuardedRhs (map resolveGuard guards) body
    resolveGuard (PatGuard guardPattern bound) = PatGuard (resolvePatternAliases context guardPattern) bound
    resolveGuard other = other

resolvePatternAliases :: Context -> Pattern -> Pattern
resolvePatternAliases context = go . normalizePattern
  where
    go pattern = case pattern of
        PatCon constructor arguments -> PatCon (resolveAlias context constructor) (map go arguments)
        PatAs name inner -> PatAs name (go inner)
        PatTuple elements -> PatTuple (map go elements)
        PatList elements -> PatList (map go elements)
        _ -> pattern

-- | exposes the constructor or literal below as-patterns for column type inference.
inferencePattern :: Pattern -> Pattern
inferencePattern pattern = case normalizePattern pattern of
    PatAs _ nested -> inferencePattern nested
    normalized -> normalized

-- | infers a target meta from the first constructor or literal branch.
inferMetaTargetType :: Context -> Expression -> [CaseBranch] -> Elab Expression
inferMetaTargetType context targetType branches = case targetType of
    MetaVar i -> do
        case firstBranchConstructor branches of
            Just constructor ->
                case findConstructorType constructor (Map.toList (contextData context)) of
                    Just (dataName, info) -> do
                        parameters <- mapM (\(_, paramName, parameterType) -> freshNamedMeta (Just paramName) context parameterType) (dataParams info)
                        let inferred = foldl (Application Explicit) (Variable dataName) parameters
                        unify context (MetaVar i) inferred
                        zonk inferred
                    Nothing -> pure targetType
            Nothing -> case firstBranchLiteral branches of
                Just literal -> do
                    let inferred = literalExpressionType literal
                    unify context (MetaVar i) inferred
                    pure inferred
                Nothing -> pure targetType
    _ -> pure targetType

firstBranchConstructor :: [CaseBranch] -> Maybe Identifier
firstBranchConstructor [] = Nothing
firstBranchConstructor (CaseBranch (PatCon constructor _) _ _ : _) = Just constructor
firstBranchConstructor (_ : rest) = firstBranchConstructor rest

firstBranchLiteral :: [CaseBranch] -> Maybe Literal
firstBranchLiteral [] = Nothing
firstBranchLiteral (CaseBranch (PatLit literal) _ _ : _) = Just literal
firstBranchLiteral (_ : rest) = firstBranchLiteral rest

findConstructorType :: Identifier -> [(Identifier, DataInfo)] -> Maybe (Identifier, DataInfo)
findConstructorType _ [] = Nothing
findConstructorType constructor ((dataName, info) : rest)
    | any ((== constructor) . fst) (dataConstructors info) = Just (dataName, info)
    | otherwise = findConstructorType constructor rest

literalExpressionType :: Literal -> Expression
literalExpressionType (LitInt _) = PrimType PTInt
literalExpressionType (LitFloat _) = PrimType PTFloat
literalExpressionType (LitChar _) = PrimType PTChar
literalExpressionType (LitString _) = Application Explicit (Variable (Identifier "List")) (PrimType PTChar)

literalPrimitiveType :: Literal -> Maybe PrimType
literalPrimitiveType (LitInt _) = Just PTInt
literalPrimitiveType (LitFloat _) = Just PTFloat
literalPrimitiveType (LitChar _) = Just PTChar
literalPrimitiveType (LitString _) = Nothing

hasDefaultPattern :: Context -> [CaseBranch] -> Bool
hasDefaultPattern context = any isDefault
  where
    isDefault branch@(CaseBranch pattern _ _) =
        isIrrefutableInContext context pattern && hasUnconditionalRhs context branch

isIrrefutableInContext :: Context -> Pattern -> Bool
isIrrefutableInContext _ PatWild = True
isIrrefutableInContext _ (PatVar _) = True
isIrrefutableInContext _ (PatHidden _) = True
isIrrefutableInContext context (PatAs _ inner) = isIrrefutableInContext context inner
isIrrefutableInContext context (PatCon constructor subPatterns) =
    case findConstructorType constructor (Map.toList (contextData context)) of
        Just (_, dataInfo) ->
            length (dataConstructors dataInfo) == 1
                && all (isIrrefutableInContext context) subPatterns
        Nothing -> False
isIrrefutableInContext _ _ = False

hasUnconditionalRhs :: Context -> CaseBranch -> Bool
hasUnconditionalRhs context (CaseBranch pat rhss wheres) =
    any isUnconditional rhss
  where
    patNames = patternBindings pat
    whereNames = concatMap statementBindings wheres
    envWithPat = foldr (\v -> insertVar v (VNeutral (NVar v))) (contextEnv context) patNames
    envWithWheres = insertWheres envWithPat wheres
    localsWithBranch = patNames ++ whereNames ++ contextLocals context
    isUnconditional (GuardedRhs guards _) = go envWithWheres localsWithBranch guards
    go _ _ [] = True
    go env locals (BoolGuard expr : rest) =
        isAlwaysTrueGuard env locals expr && go env locals rest
    go env locals (PatGuard guardPat _ : rest) =
        isIrrefutableInContext context guardPat
            && let gNames = patternBindings guardPat
                   env' = foldr (\v -> insertVar v (VNeutral (NVar v))) env gNames
                in go env' (gNames ++ locals) rest

isAlwaysTrueGuard :: Environment -> [Identifier] -> Expression -> Bool
isAlwaysTrueGuard env locals expr =
    Identifier "True" `notElem` locals
        && case unwrapGlued (evaluate env expr) of
            VCon (Identifier "True") [] -> True
            _ -> False

checkPrimitiveCaseBranches ::
    (Context -> Expression -> Elab (Expression, Expression)) ->
    (Context -> Expression -> Expression -> Elab Expression) ->
    (Context -> [Statement] -> Elab (Context, [Statement])) ->
    Context ->
    Expression ->
    PrimType ->
    Expression ->
    Maybe (Identifier, Expression) ->
    [CaseBranch] ->
    Elab [CaseBranch]
checkPrimitiveCaseBranches synthesizeElab' checkElab' checkWheres' context elabTarget pt expType mMotive branches = case pt of
    PTIO -> throwError (CannotMatchOnNonDataType (PrimType PTIO))
    _ -> do
        let defaultSeen = hasDefaultPattern context branches
        if not defaultSeen
            then throwError (NonExhaustivePatternMatch (Identifier (prettyPrimType pt)) [Identifier "_"])
            else traverse (checkPrimitiveBranch synthesizeElab' checkElab' checkWheres' context elabTarget pt expType mMotive) branches

checkPrimitiveBranch ::
    (Context -> Expression -> Elab (Expression, Expression)) ->
    (Context -> Expression -> Expression -> Elab Expression) ->
    (Context -> [Statement] -> Elab (Context, [Statement])) ->
    Context ->
    Expression ->
    PrimType ->
    Expression ->
    Maybe (Identifier, Expression) ->
    CaseBranch ->
    Elab CaseBranch
checkPrimitiveBranch synthesizeElab' checkElab' checkWheres' context elabTarget primitiveType expected mMotive (CaseBranch pattern rhss wheres) = do
    (effectivePattern, branchContext) <- checkPrimitivePattern primitiveType context pattern
    let branchExpected = case mMotive of
            Just (mv, elabMtype) -> substitute mv (maybe elabTarget Literal (literalOf effectivePattern)) elabMtype
            Nothing -> expected
    checkAndRebuildBranch synthesizeElab' checkElab' checkWheres' branchContext branchExpected effectivePattern rhss wheres
  where
    literalOf matched = case matched of
        PatLit literal -> Just literal
        PatAs _ inner -> literalOf inner
        _ -> Nothing

{- | checks a pattern for a value of a primitive type and brings its variables into scope.
a name stands beside the pattern that it is given to, which still has to fit. a number is also a
pattern for a float.
-}
checkPrimitivePattern :: PrimType -> Context -> Pattern -> Elab (Pattern, Context)
checkPrimitivePattern primitiveType context pattern = case pattern of
    PatWild -> pure (PatWild, context)
    PatVar name -> pure (PatVar name, named name)
    PatAs name inner -> do
        (checked, innerContext) <- checkPrimitivePattern primitiveType (named name) inner
        pure (if checked == PatWild then PatVar name else PatAs name checked, innerContext)
    PatLit literal -> do
        checkedLiteral <- normalizeLiteralPattern context literal (PrimType primitiveType)
        pure (PatLit checkedLiteral, context)
    _ -> throwError (CannotMatchOnNonDataType (PrimType primitiveType))
  where
    named name = extendContextType name (PrimType primitiveType) context

{- | checks the branches of a match on a member of a quotient.

a class is not data, so it has no constructors to match: a quotient is only taken apart by its lift,
which is how Lean reads it too. a branch may still name the class with a variable or ignore it
with a wildcard, and one such branch with no guard must be present, as for a primitive type.
any other pattern is refused as a match on something that is not data.
-}
checkClassCaseBranches ::
    (Context -> Expression -> Elab (Expression, Expression)) ->
    (Context -> Expression -> Expression -> Elab Expression) ->
    (Context -> [Statement] -> Elab (Context, [Statement])) ->
    Context ->
    Expression ->
    Expression ->
    Expression ->
    Maybe (Identifier, Expression) ->
    [CaseBranch] ->
    Elab [CaseBranch]
checkClassCaseBranches synthesizeElab' checkElab' checkWheres' context elabTarget classType expected mMotive branches
    | not (all namesTheClass branches) = throwError (CannotMatchOnNonDataType classType)
    | not (hasDefaultPattern context branches) = throwError (NonExhaustivePatternMatch (Identifier "Quot") [Identifier "_"])
    | otherwise = traverse checkClassBranch branches
  where
    namesTheClass (CaseBranch pattern _ _) = case pattern of
        PatVar _ -> True
        PatAs _ PatWild -> True
        PatWild -> True
        _ -> False
    checkClassBranch (CaseBranch pattern rhss wheres) = do
        let (effectivePattern, branchContext) = case pattern of
                PatVar name -> (PatVar name, extendContextType name classType context)
                PatAs name _ -> (PatVar name, extendContextType name classType context)
                _ -> (PatWild, context)
            branchExpected = case mMotive of
                Just (motiveVariable, elabMotiveType) -> substitute motiveVariable elabTarget elabMotiveType
                Nothing -> expected
        checkAndRebuildBranch synthesizeElab' checkElab' checkWheres' branchContext branchExpected effectivePattern rhss wheres

checkAndRebuildBranch ::
    (Context -> Expression -> Elab (Expression, Expression)) ->
    (Context -> Expression -> Expression -> Elab Expression) ->
    (Context -> [Statement] -> Elab (Context, [Statement])) ->
    Context ->
    Expression ->
    Pattern ->
    [GuardedRhs] ->
    [Statement] ->
    Elab CaseBranch
checkAndRebuildBranch synthesizeElab' checkElab' checkWheres' context expected pattern rhss wheres = do
    (whereContext, elaboratedWheres) <-
        if null wheres
            then pure (context, [])
            else checkWheres' context wheres
    elaboratedRhss <- checkGuardedRhss synthesizeElab' checkElab' whereContext expected rhss
    pure (CaseBranch pattern elaboratedRhss elaboratedWheres)

checkDataCaseBranches ::
    (Context -> Expression -> Elab (Expression, Expression)) ->
    (Context -> Expression -> Expression -> Elab Expression) ->
    (Context -> [Statement] -> Elab (Context, [Statement])) ->
    Context ->
    Expression ->
    Expression ->
    Expression ->
    Maybe (Identifier, Expression) ->
    [CaseBranch] ->
    Elab [CaseBranch]
checkDataCaseBranches synthesizeElab' checkElab' checkWheres' context elabTarget whnfTargetType expType mMotive branches = do
    let (headExpr, typeArgs) = unfoldApp whnfTargetType
    dataTypeName <- case headExpr of
        Variable ident -> pure ident
        VoidType -> pure (Identifier "Void")
        other -> throwError (CannotMatchOnNonDataType other)
    dataInfo <- case Map.lookup dataTypeName (contextData context) of
        Just info -> pure info
        Nothing -> throwError (CannotMatchOnNonDataType headExpr)
    let numParams = length (dataParams dataInfo)
        (paramArgs, indexArgs) = splitAt numParams typeArgs
        paramArgsExprs = map snd paramArgs
        indexArgsExprs = map snd indexArgs
        expectedConstructors = map fst (dataConstructors dataInfo)
    expectedNonAbsurd <-
        filterM
            ( \cName ->
                isConNonAbsurd
                    context
                    dataInfo
                    paramArgsExprs
                    indexArgsExprs
                    dataTypeName
                    cName
            )
            expectedConstructors
    let constructorsOf rows =
            [ c
            | branch@(CaseBranch (PatCon c subPatterns) _ _) <- rows
            , all (isIrrefutableInContext context) subPatterns
            , hasUnconditionalRhs context branch
            ]
        hasDefault = hasDefaultPattern context branches
        missingAfter rows = filter (`notElem` constructorsOf rows) expectedNonAbsurd
        missingConstructors = missingAfter branches
        fitsAll rows = null (missingAfter rows) && not (null (constructorsOf rows))
    if not hasDefault && not (null missingConstructors) && dataTypeName /= Identifier "Void"
        then throwError (NonExhaustivePatternMatch dataTypeName missingConstructors)
        else
            traverse
                ( checkBranch
                    synthesizeElab'
                    checkElab'
                    checkWheres'
                    context
                    elabTarget
                    dataInfo
                    paramArgsExprs
                    indexArgsExprs
                    dataTypeName
                    whnfTargetType
                    mMotive
                    expType
                )
                (withoutIdleWildcards fitsAll branches)

-- | an equation between two terms, with the type that both have when it is known.
data IndexEquation = IndexEquation
    { equationType :: !(Maybe Expression)
    , equationLeft :: !Expression
    , equationRight :: !Expression
    }

-- | what the two sides of an equation are. a name may be that of a type and of a constructor, and only this tells which one is meant.
data EquationMembers = Types | Values | UnknownMembers
    deriving (Eq, Show)

-- | what the sides of an equation are, read from the type of the equation.
equationMembers :: Context -> IndexEquation -> EquationMembers
equationMembers context equation = case weakHeadNormalType context <$> equationType equation of
    Just (Universe _) -> Types
    Just (MetaVar _) -> UnknownMembers
    Just _ -> Values
    Nothing -> UnknownMembers

{- | the equations between the arguments of two applications of one function, given the type of the function.
the type of an argument may mention the arguments before it, which are taken from the left side: they are
equal to those of the right side once the equations before have been solved.
-}
argumentEquations :: Context -> Maybe Expression -> [(Visibility, Expression)] -> [Expression] -> [IndexEquation]
argumentEquations context functionType lefts rights = case (weakHeadNormalType context <$> functionType, lefts, rights) of
    (Just (Pi _ parameter domain codomain), (_, left) : otherLefts, right : otherRights) ->
        IndexEquation (Just domain) left right : argumentEquations context (Just (substitute parameter left codomain)) otherLefts otherRights
    (_, _, _) -> zipWith (IndexEquation Nothing . snd) lefts rights

-- | the kind of a datatype: its parameters, its indices and its sort.
dataKind :: DataInfo -> Expression
dataKind dataInfo = foldr (\(visibility, parameter, ty) codomain -> Pi visibility parameter ty codomain) (dataUniverse dataInfo) (dataParams dataInfo)

data IndexUnifyResult
    = Unified ![(Identifier, Expression)]
    | AbsurdClash
    | StuckUnify !Expression !Expression
    deriving (Eq, Show)

-- | the type of a constructor with the parameters of its datatype, which are hidden arguments.
constructorFullType :: DataInfo -> Expression -> Expression
constructorFullType dataInfo localConType =
    foldr (\(_, p, ty) codom -> Pi Implicit p ty codom) localConType (usedDataParameters dataInfo localConType)

-- | the parameters of a datatype that the type of a constructor depends on, which its full type binds first.
usedDataParameters :: DataInfo -> Expression -> [(Visibility, Identifier, Expression)]
usedDataParameters dataInfo localConType = snd (foldr step (freeVariables localConType, []) (dataParams dataInfo))
  where
    step param@(_, p, ty) (needed, acc)
        | Set.member p needed = (Set.union needed (freeVariables ty), param : acc)
        | otherwise = (needed, acc)

isDataConstructor :: Context -> Identifier -> Bool
isDataConstructor ctx alias =
    let ident = resolveAlias ctx alias
     in any (any ((== ident) . fst) . dataConstructors) (Map.elems (contextData ctx))

isDataTypeName :: Context -> Identifier -> Bool
isDataTypeName ctx alias =
    let ident = resolveAlias ctx alias
     in ident == Identifier "Void" || Map.member ident (contextData ctx)

{- | tell whether an expression head forms a type.

a type former is not injective in a theory without an axiom that says so, and
two different types can be equal to a reasoner who is given a proof. a clash
between two types therefore never shows that a match is impossible, and two
types with the same head are never compared by their arguments; the
unification is only stuck. a name that is both a type and a constructor is
the constructor in an equation between values, and may be the type otherwise.
-}
isTypeFormer :: Context -> EquationMembers -> Expression -> Bool
isTypeFormer ctx members expr = case stripLocated expr of
    PrimType _ -> True
    VoidType -> True
    Identity -> True
    Quotient QuotientType -> True
    Universe _ -> True
    Pi{} -> True
    Variable v -> isDataTypeName ctx v && (members /= Values || not (isDataConstructor ctx v))
    _ -> False

isRefinableVar :: Context -> Set.Set Identifier -> Identifier -> Bool
isRefinableVar ctx impVars v =
    Set.member v impVars
        || ( v `elem` contextLocals ctx
                && Map.notMember v (contextValues ctx)
                && Map.notMember v (contextData ctx)
                && not (isDataConstructor ctx v)
           )

applyRefinements :: [(Identifier, Expression)] -> Expression -> Expression
applyRefinements refinements expr =
    foldl (\e (v, term) -> substitute v term e) expr refinements

applyRefinementsToContext :: [(Identifier, Expression)] -> Context -> Context
applyRefinementsToContext refinements initialCtx =
    foldl applyOne initialCtx refinements
  where
    applyOne ctx (var, term) =
        let varTy = Map.findWithDefault (Universe TypeLevel) var (contextTypes ctx)
            ctxWithDef = extendContextDefinition var varTy term ctx
            updatedTypes =
                Map.mapWithKey
                    (\k ty -> if k == var then ty else substitute var term ty)
                    (contextTypes ctxWithDef)
         in ctxWithDef{contextTypes = updatedTypes}

{- | tell whether a variable stands below constructors of data only, so that no value of it can equal the expression.
the expression is a value, and so is every argument that is looked into: a type may equal one that mentions it.
a proof on the way hides the variable: any two proofs of one proposition are equal, so data that holds
a proof can equal data that holds a proof about itself.
-}
occursRigidlyUnderConstructor :: Context -> Identifier -> Expression -> Bool
occursRigidlyUnderConstructor context v expr = case unfoldApp (weakHeadNormalType context expr) of
    (Variable c, args)
        | isDataConstructor context c && not (isPropConstructor context c) ->
            or
                [ stripLocated (weakHeadNormalType context arg) == Variable v || occursRigidlyUnderConstructor context v arg
                | ((Explicit, arg), equation) <- zip args (argumentEquations context (Map.lookup c (contextTypes context)) args (map snd args))
                , equationMembers context equation == Values
                ]
    _ -> False

{- | tell whether an expression is headed by a constructor of a proposition.

proofs of one proposition are interchangeable, so a clash between two of them,
or a proof occurring inside itself, shows nothing is impossible. the caller
reports such a pair as stuck instead of absurd.
-}
isProofHead :: Context -> Expression -> Bool
isProofHead context expression = case fst (unfoldApp (weakHeadNormalType context expression)) of
    Variable name -> isPropConstructor context name
    _ -> False

isListConstructor :: Context -> Identifier -> Bool
isListConstructor ctx c =
    let resolved = resolveAlias ctx c
     in resolved == Identifier "[]" || resolved == Identifier ":"

-- | what an equation between two built values says about their parts.
data PartEquations parts
    = -- | both have one form, so the parts are equal in pairs.
      Equations parts
    | -- | the forms differ, so the values do.
      DifferentForms
    | -- | one side does not show its form.
      UnknownForm
    deriving (Functor)

{- | takes the equation between a text and a list constructor with its arguments apart.
the rest of the text stays a literal and is shorter than the text, so taking it apart again ends. a cell
made of the first character and the rest would be packed into the same text again.
-}
textEquations :: Text.Text -> Identifier -> [(Visibility, Expression)] -> PartEquations [(Expression, Expression)]
textEquations text constructor arguments = case (Text.uncons text, constructor, [argument | (Explicit, argument) <- arguments]) of
    (Nothing, Identifier "[]", []) -> Equations types
    (Just (character, rest), Identifier ":", [first, others]) -> Equations (types ++ [(Literal (LitChar character), first), (Literal (LitString rest), others)])
    (Nothing, Identifier ":", _) -> DifferentForms
    (Just _, Identifier "[]", _) -> DifferentForms
    _ -> UnknownForm
  where
    types = [(PrimType PTChar, argument) | (visibility, argument) <- arguments, visibility /= Explicit]

{- | solve the equations between the indices of a constructor and the indices of
the type being matched, giving the variables they refine.

a variable that can be refined is replaced by the other side, and the
constructors of data are taken apart because they are injective and disjoint.
a type former is never taken apart, since that is an assumption the theory does
not make, so an equation between two different types is stuck. the type of an
equation says whether its sides are types. a clash between
constructors of data is absurd, and a clash that involves proofs or types never
is. the result lists the refinements, or says that the match is impossible, or
returns the equation it could not solve.
-}
unifyDependentIndices ::
    Context ->
    Set.Set Identifier ->
    [IndexEquation] ->
    Elab IndexUnifyResult
unifyDependentIndices context impVars = go []
  where
    go subst [] = pure (Unified subst)
    go subst (equation : rest) = do
        zt <- zonk (applyRefinements subst (equationLeft equation))
        zu <- zonk (applyRefinements subst (equationRight equation))
        members <- equationMembers context . (\ty -> equation{equationType = ty}) <$> traverse (zonk . applyRefinements subst) (equationType equation)
        let t = weakHeadNormalType context zt
            u = weakHeadNormalType context zu
        if alphaEquivalent t u
            then go subst rest
            else case (t, u) of
                (Variable v, MetaVar _)
                    | Set.member v impVars -> bindVar members v u subst rest
                (MetaVar _, Variable v)
                    | Set.member v impVars -> bindVar members v t subst rest
                (MetaVar _, _) -> tryMeta t u subst rest
                (_, MetaVar _) -> tryMeta t u subst rest
                (Variable v1, Variable v2)
                    | isRefinableVar context impVars v1 && isRefinableVar context impVars v2 ->
                        if Set.member v1 impVars && Set.notMember v2 impVars
                            then bindVar members v1 (Variable v2) subst rest
                            else
                                if Set.member v2 impVars && Set.notMember v1 impVars
                                    then bindVar members v2 (Variable v1) subst rest
                                    else bindVar members v1 (Variable v2) subst rest
                (Variable v, _)
                    | isRefinableVar context impVars v -> bindVar members v u subst rest
                (_, Variable v)
                    | isRefinableVar context impVars v -> bindVar members v t subst rest
                _ -> do
                    proofs <- if members == Types then pure False else interchangeableProofs context t u
                    if proofs then go subst rest else decomposeHeads members t u subst rest

    tryMeta t u subst rest = do
        ok <- catchElab (unify context t u >> pure True) (const (pure False))
        if ok
            then go subst rest
            else pure (StuckUnify t u)

    bindVar members v term subst rest
        | Set.member v (freeVariables term) =
            if members == Values && occursRigidlyUnderConstructor context v term
                then pure AbsurdClash
                else pure (StuckUnify (Variable v) term)
        | otherwise =
            let subst' = [(k, substitute v term val) | (k, val) <- subst] ++ [(v, term)]
             in go subst' rest

    decomposeHeads members t u subst rest =
        let (h1, args1) = unfoldApp t
            (h2, args2) = unfoldApp u
         in case (h1, h2) of
                (MetaVar _, _) -> tryMeta t u subst rest
                (_, MetaVar _) -> tryMeta t u subst rest
                _
                    | members == Types || isTypeFormer context members h1 || isTypeFormer context members h2 ->
                        settleTypeFormers t u subst rest
                (Literal (LitString text), Variable c)
                    | isListConstructor context c -> takeApart (textEquations text (resolveAlias context c) args2) t u subst rest
                (Variable c, Literal (LitString text))
                    | isListConstructor context c -> takeApart (map swap <$> textEquations text (resolveAlias context c) args1) t u subst rest
                (Literal l1, Literal l2)
                    | l1 == l2 -> go subst rest
                    | otherwise -> pure AbsurdClash
                (Reflexivity, Reflexivity)
                    | length args1 == length args2 ->
                        go subst (zipWith3 IndexEquation (Just (Universe TypeLevel) : map (Just . snd) args1) (map snd args1) (map snd args2) ++ rest)
                (Variable c1, Variable c2)
                    | isDataConstructor context c1
                    , isDataConstructor context c2 ->
                        decomposeConstructors (resolveAlias context c1 == resolveAlias context c2) (Map.lookup c1 (contextTypes context)) (args1, args2) t u subst rest
                _
                    | definitionallyEqual context t u -> go subst rest
                    | otherwise -> pure (StuckUnify t u)

    -- two constructors of data clash when they differ. one constructor with two forms of arguments shows nothing.
    decomposeConstructors sameConstructor constructorType (args1, args2) t u subst rest
        | sameConstructor && map fst args1 == map fst args2 = if isProofHead context t then decomposeCautiously t u subst pairs rest else go subst (pairs ++ rest)
        | sameConstructor || isProofHead context t || isProofHead context u = pure (StuckUnify t u)
        | otherwise = pure AbsurdClash
      where
        pairs = argumentEquations context constructorType args1 (map snd args2)

    -- the equations between the parts of two sides, when both have the same form.
    takeApart outcome t u subst rest = case outcome of
        Equations pairs -> go subst (map (uncurry (IndexEquation Nothing)) pairs ++ rest)
        DifferentForms -> pure AbsurdClash
        UnknownForm -> pure (StuckUnify t u)

    {- \| settle an equation in which at least one side is a type former.

    a type former is neither injective nor disjoint from another one, so the
    equation is never taken apart to refine a variable, however many
    arguments the two sides share. it holds only when both sides are
    definitionally equal. a side that still holds an unsolved metavariable is
    handed to ordinary unification, which may solve the metavariable but never
    refines a variable, because that is inference and not an assumption.
    anything else is stuck. -}
    settleTypeFormers t u subst rest
        | definitionallyEqual context t u = go subst rest
        | not (null (orderedMetaIds t) && null (orderedMetaIds u)) = tryMeta t u subst rest
        | otherwise = pure (StuckUnify t u)

    decomposeCautiously t u subst pairs rest = do
        outcome <- go subst pairs
        case outcome of
            Unified refined -> go refined rest
            AbsurdClash -> pure (StuckUnify t u)
            stuck -> pure stuck

{- | unify the two ends of an identity proof for a match on reflexivity.

when the identity ranges over a proposition both ends are proofs, and any two
proofs of one proposition are equal, so no clash between them shows the match is
impossible and nothing is refined. over data in a type the ends are unified as
indices of a family.
-}
unifyIdentityEnds :: Context -> Expression -> Expression -> Expression -> Elab IndexUnifyResult
unifyIdentityEnds context typeA lhs rhs
    | isProposition context typeA = pure (Unified [])
    | otherwise = unifyDependentIndices context Set.empty [IndexEquation (Just typeA) lhs rhs]

isIdentityReflPossible :: Context -> Expression -> Expression -> Expression -> Elab Bool
isIdentityReflPossible context typeA lhs rhs = do
    saved <- get
    res <- unifyIdentityEnds context typeA lhs rhs
    put saved
    pure $ case res of
        AbsurdClash -> False
        _ -> True

{- | take the type and the end that a reflexivity pattern names from the identity type.

an identity proof has no content at run time, so a match must never read the
type or the end from it. both are the arguments of the identity type being
matched, and a pattern variable for either stands for that argument in the
branch. the argument is written into the branch where the variable is used, so
an end that is never read is never computed and one that is read is computed
where it is read, as the reference checker does. the reflexivity constructor
and its two wildcard fields remain until canonicalReflexivityBranch checks
whether the ends agree; a pattern that matches deeper than a variable or a
wildcard keeps its form, and the evaluator refuses to read what it cannot see.
-}
bindReflexivityFields :: [Pattern] -> Expression -> Expression -> CaseBranch -> CaseBranch
bindReflexivityFields patterns typeA endpoint branch = case patterns of
    [typePattern, endPattern]
        | Just typeName <- fieldName typePattern
        , Just endName <- fieldName endPattern ->
            writeField typeSlot typeA (writeField endSlot endpoint (renamed typeName endName))
    _ -> branch
  where
    typeSlot = Identifier "type#"
    endSlot = Identifier "end#"
    reflexivityBranch = branch{branchPattern = PatCon (Identifier "Refl") [PatWild, PatWild]}
    renamed typeName endName = renameField typeName typeSlot (renameField endName endSlot reflexivityBranch)

    fieldName pattern = case pattern of
        PatWild -> Just Nothing
        PatVar name -> Just (Just name)
        _ -> Nothing

{- | renames the pattern variable of a field to a slot name no program can write.

both fields are renamed before either is written, so a name that the written
value mentions is never replaced twice. a field matched by a wildcard has no name.
-}
renameField :: Maybe Identifier -> Identifier -> CaseBranch -> CaseBranch
renameField fieldVariable slot branch = case fieldVariable of
    Nothing -> branch
    Just name -> substituteBranch name (Variable slot) branch

-- | writes the value of a field into every place its slot name is read.
writeField :: Identifier -> Expression -> CaseBranch -> CaseBranch
writeField = substituteBranch

{- | make a match on reflexivity compute on every proof when the two ends agree.

every proof of an identity between definitionally equal ends is the reflexivity
proof, so a branch for a plain reflexivity pattern is the only branch and needs
nothing from the proof. the elaborator evaluates a match only on a canonical
proof, so the pattern becomes a wildcard, which selects the branch even when the
proof is a variable, as the kernel does for the equality eliminator. a pattern
that names the type or the end, and a proof between ends that differ, are kept.
-}
canonicalReflexivityBranch :: Context -> Expression -> Expression -> CaseBranch -> CaseBranch
canonicalReflexivityBranch context lhs rhs branch = case branchPattern branch of
    PatCon (Identifier "Refl") []
        | endsAgree -> branch{branchPattern = PatWild}
    PatCon (Identifier "Refl") [PatWild, PatWild]
        | endsAgree -> branch{branchPattern = PatWild}
    _ -> branch
  where
    endsAgree = definitionallyEqual context lhs rhs

checkIdentityCaseBranches ::
    (Context -> Expression -> Elab (Expression, Expression)) ->
    (Context -> Expression -> Expression -> Elab Expression) ->
    (Context -> [Statement] -> Elab (Context, [Statement])) ->
    Context ->
    Expression ->
    Expression ->
    Expression ->
    Expression ->
    Expression ->
    Expression ->
    Maybe (Identifier, Expression) ->
    [CaseBranch] ->
    Elab [CaseBranch]
checkIdentityCaseBranches synthesizeElab' checkElab' checkWheres' context elabTarget whnfTargetType typeA lhs rhs expType mMotive branches = do
    reflPossible <- isIdentityReflPossible context typeA lhs rhs
    let hasReflBranch =
            any
                ( \branch@(CaseBranch pat _ _) -> case pat of
                    PatCon (Identifier "Refl") subPatterns ->
                        all (isIrrefutableInContext context) subPatterns && hasUnconditionalRhs context branch
                    _ -> False
                )
        hasDefault = hasDefaultPattern context branches
    if reflPossible && not (hasReflBranch branches) && not hasDefault
        then throwError (NonExhaustivePatternMatch (Identifier "Id") [Identifier "Refl"])
        else map (canonicalReflexivityBranch context lhs rhs) <$> traverse checkIdBranch (withoutIdleWildcards hasReflBranch branches)
  where
    checkIdBranch (CaseBranch pat rhss wheres) =
        checkIdBranchPat pat pat rhss wheres

    checkIdBranchPat origPat pat rhss wheres = case pat of
        PatWild ->
            rebuildWith origPat context (motiveOrExp elabTarget) rhss wheres
        PatVar v ->
            rebuildWith origPat (extendContextType v whnfTargetType context) (motiveOrExp elabTarget) rhss wheres
        PatAs name inner -> do
            let ctx' = extendContextType name whnfTargetType context
            checked <- checkIdentityCaseBranches synthesizeElab' checkElab' checkWheres' ctx' elabTarget whnfTargetType typeA lhs rhs expType mMotive [CaseBranch inner rhss wheres]
            case checked of
                [b] -> pure b{branchPattern = origPat}
                _ -> pure (CaseBranch origPat rhss wheres)
        PatCon (Identifier "Refl") argPatterns
            | length argPatterns /= 0 && length argPatterns /= 2 ->
                throwError (ArityMismatch (Identifier "Refl") 2 (length argPatterns))
            | otherwise -> do
                res <- unifyIdentityEnds context typeA lhs rhs
                case res of
                    AbsurdClash -> throwError (TypeMismatch lhs rhs)
                    StuckUnify l r -> throwError (DependentEliminationFailed l r)
                    Unified refinements -> do
                        let unifiedA = applyRefinements refinements typeA
                            unifiedX = applyRefinements refinements lhs
                            conApp = Application Explicit (Application Explicit Reflexivity unifiedA) unifiedX
                        kindA <- catchElab (snd <$> synthesizeElab' (typeConstructorContext context) unifiedA) (const (pure (Universe TypeLevel)))
                        (extCtx, checkedFields) <- case argPatterns of
                            [pA, pX] -> do
                                (ctx1, _, checkedA) <- bindReflexivityField context kindA unifiedA pA
                                (ctx2, _, checkedX) <- bindReflexivityField ctx1 unifiedA unifiedX pX
                                pure (ctx2, [checkedA, checkedX])
                            _ -> pure (context, [])
                        let refinedCtx = applyRefinementsToContext refinements extCtx
                            (refContext, branchExpected) = refineTarget elabTarget whnfTargetType conApp (fmap (applyRefinements refinements) <$> mMotive) (applyRefinements refinements expType) refinedCtx
                        rebuilt <- rebuildWith (PatCon (Identifier "Refl") checkedFields) refContext branchExpected rhss wheres
                        pure (bindReflexivityFields argPatterns unifiedA unifiedX rebuilt)
        PatCon other _ ->
            throwError (UnknownConstructor (Identifier "Id") other)
        PatLit literal -> do
            checkLiteralPattern context literal whnfTargetType
            rebuildWith origPat context (motiveOrExp elabTarget) rhss wheres
        _ ->
            rebuildWith origPat context (motiveOrExp elabTarget) rhss wheres

    motiveOrExp scrutExpr = case mMotive of
        Just (mv, mtype) -> substitute mv scrutExpr mtype
        Nothing -> expType

    rebuildWith origPat ctx expected rhss wheres = do
        b <- checkAndRebuildBranch synthesizeElab' checkElab' checkWheres' ctx expected origPat rhss wheres
        pure b{branchPattern = origPat}

isConNonAbsurd ::
    Context ->
    DataInfo ->
    [Expression] ->
    [Expression] ->
    Identifier ->
    Identifier ->
    Elab Bool
isConNonAbsurd context dataInfo paramArgs indexArgs dataTypeName cName = do
    localConType <-
        case lookup cName (dataConstructors dataInfo) of
            Just ty -> pure ty
            Nothing -> throwError (UnknownConstructor dataTypeName cName)
    let fullConType = constructorFullType dataInfo localConType
        allTargetArgs = paramArgs ++ indexArgs
    saved <- get
    conRetArgs <- extractConReturnArgs context fullConType dataTypeName
    res <- case conRetArgs of
        Just cargs
            | length cargs == length allTargetArgs -> do
                unifyRes <- unifyDependentIndices context Set.empty (argumentEquations context (Just (dataKind dataInfo)) (map ((,) Explicit) cargs) allTargetArgs)
                pure $ case unifyRes of
                    AbsurdClash -> False
                    _ -> True
            | otherwise -> pure True
        Nothing -> pure False
    put saved
    pure res

extractConReturnArgs ::
    Context -> Expression -> Identifier -> Elab (Maybe [Expression])
extractConReturnArgs context expr dataTypeName = do
    let w = weakHeadNormalType context expr
    case w of
        Pi _ param dom codom -> do
            m <- freshNamedMeta (Just param) context dom
            extractConReturnArgs context (substitute param m codom) dataTypeName
        VoidType | dataTypeName == Identifier "Void" -> pure (Just [])
        other ->
            let (headExpr, allArgs) = unfoldApp other
             in case headExpr of
                    Variable dt
                        | dt == dataTypeName -> pure (Just (map snd allArgs))
                    _ -> pure Nothing

-- | checks one branch of a match on a datatype, with the pattern that the checked branch keeps.
checkBranch ::
    (Context -> Expression -> Elab (Expression, Expression)) ->
    (Context -> Expression -> Expression -> Elab Expression) ->
    (Context -> [Statement] -> Elab (Context, [Statement])) ->
    Context ->
    Expression ->
    DataInfo ->
    [Expression] ->
    [Expression] ->
    Identifier ->
    Expression ->
    Maybe (Identifier, Expression) ->
    Expression ->
    CaseBranch ->
    Elab CaseBranch
checkBranch synthesizeElab' checkElab' checkWheres' context elabTarget dataInfo paramArgs indexArgs dataTypeName whnfTargetType mMotive expType (CaseBranch pat rhss wheres) =
    case pat of
        PatCon con arguments ->
            checkConstructorBranch synthesizeElab' checkElab' checkWheres' context elabTarget dataInfo paramArgs indexArgs dataTypeName whnfTargetType mMotive expType con arguments rhss wheres
        PatAs name inner -> do
            let context' = extendContextType name whnfTargetType context
            branch <- checkBranch synthesizeElab' checkElab' checkWheres' context' elabTarget dataInfo paramArgs indexArgs dataTypeName whnfTargetType mMotive expType (CaseBranch inner rhss wheres)
            pure branch{branchPattern = PatAs name (branchPattern branch)}
        PatLit literal -> do
            checkLiteralPattern context literal whnfTargetType
            checkBody context
        PatVar name -> checkBody (extendContextType name whnfTargetType context)
        _ -> checkBody context
  where
    checkBody bodyContext = checkAndRebuildBranch synthesizeElab' checkElab' checkWheres' bodyContext branchExpected pat rhss wheres
    branchExpected = case mMotive of
        Just (mv, mtype) -> substitute mv elabTarget mtype
        Nothing -> expType

-- | a variable for each argument of a constructor pattern, whose spelling starts with the given text when the program gives none.
argumentVariables :: Text.Text -> [Pattern] -> Elab [Identifier]
argumentVariables spelling arguments = traverse argumentVariable (zip [0 :: Int ..] arguments)
  where
    argumentVariable (index, argument) = case argument of
        PatVar sourceName -> pure sourceName
        _ -> freshLocal (Identifier (spelling <> Text.pack (show index)))

{- | the pattern a checked branch keeps, which binds every variable that its body can mention.
the types of the later fields may mention a field that the program leaves out, and an argument found
by unification then mentions it too. so a hidden field gets its name in the pattern, a wildcard
becomes the variable of its field, and a field matched further keeps its variable beside the match.
a name missing here would be free in the stored definition, where another variable could take it.
-}
checkedPattern :: Identifier -> Int -> [(Visibility, Identifier, Expression)] -> [Pattern] -> Pattern
checkedPattern constructor parameterCount binders arguments =
    PatCon constructor (map PatHidden (drop parameterCount hiddenNames) ++ zipWith named explicitNames arguments)
  where
    hiddenNames = [name | (visibility, name, _) <- binders, visibility /= Explicit]
    explicitNames = [name | (Explicit, name, _) <- binders]
    named name argument = case argument of
        PatVar _ -> argument
        PatWild -> PatVar name
        _ -> PatAs name argument

checkLiteralPattern :: Context -> Literal -> Expression -> Elab ()
checkLiteralPattern context literal targetTy = do
    let wTy = weakHeadNormalType context targetTy
    case wTy of
        MetaVar _ -> unify context wTy (literalExpressionType literal)
        PrimType PTFloat -> case literal of
            LitInt _ -> pure ()
            LitFloat _ -> pure ()
            _ -> throwError (TypeMismatch wTy (literalExpressionType literal))
        PrimType pt
            | literalPrimitiveType literal == Just pt -> pure ()
            | otherwise -> throwError (TypeMismatch wTy (literalExpressionType literal))
        _ -> throwError (TypeMismatch wTy (literalExpressionType literal))

{- | checks a literal against its column type and gives an integer the float value it denotes there.
this is the only conversion used by primitive, nested, and guard patterns.
-}
normalizeLiteralPattern :: Context -> Literal -> Expression -> Elab Literal
normalizeLiteralPattern context literal targetType = do
    checkLiteralPattern context literal targetType
    zonkedType <- zonk targetType
    pure $ case (weakHeadNormalType context zonkedType, literal) of
        (PrimType PTFloat, LitInt number) -> LitFloat (floatFromNumber (fromIntegral number))
        _ -> literal

{- | checks a branch for one constructor. its fields come into scope, and what the indices of the matched
value show about them is used in their types and in the result.
-}
checkConstructorBranch ::
    (Context -> Expression -> Elab (Expression, Expression)) ->
    (Context -> Expression -> Expression -> Elab Expression) ->
    (Context -> [Statement] -> Elab (Context, [Statement])) ->
    Context ->
    Expression ->
    DataInfo ->
    [Expression] ->
    [Expression] ->
    Identifier ->
    Expression ->
    Maybe (Identifier, Expression) ->
    Expression ->
    Identifier ->
    [Pattern] ->
    [GuardedRhs] ->
    [Statement] ->
    Elab CaseBranch
checkConstructorBranch synthesizeElab' checkElab' checkWheres' context elabTarget dataInfo _paramArgs _indexArgs dataTypeName whnfTargetType mMotive expType con allPatterns rhss wheres = do
    localConType <-
        case lookup con (dataConstructors dataInfo) of
            Just ty -> pure ty
            Nothing -> throwError (UnknownConstructor dataTypeName con)
    let fullConType = constructorFullType dataInfo localConType
        parameterCount = length (usedDataParameters dataInfo localConType)
        argPatterns = explicitPatterns allPatterns
    vars <- argumentVariables "_pat" argPatterns
    (binders, impBinders, conReturnType) <- peelConstructorBranchArgs context con (replicate parameterCount Nothing ++ map Just (hiddenPatternNames allPatterns)) vars fullConType
    let explicitBinders = [(v, ty) | (Explicit, v, ty) <- binders]
        extContext =
            foldr (\(v, ty) ctx -> extendContextType v ty ctx) context (impBinders ++ explicitBinders)
        (_, conReturnArgs) = unfoldApp conReturnType
        (_, targetTypeArgs) = unfoldApp whnfTargetType
        impSet = Set.fromList (map fst impBinders)
    refinements <-
        if length conReturnArgs == length targetTypeArgs
            then do
                res <- unifyDependentIndices extContext impSet (argumentEquations extContext (Just (dataKind dataInfo)) conReturnArgs (map snd targetTypeArgs))
                case res of
                    AbsurdClash -> throwError (TypeMismatch conReturnType whnfTargetType)
                    StuckUnify l r -> throwError (DependentEliminationFailed l r)
                    Unified refs -> pure refs
            else pure []
    let refinedExtContext = applyRefinementsToContext refinements extContext
        refinedExplicitTypes = [applyRefinements refinements ty | (_, ty) <- explicitBinders]
    (nestedContext, nestedRefs, nestedPatterns) <- bindNestedPatterns refinedExtContext [] argPatterns refinedExplicitTypes
    let allRefs = refinements ++ nestedRefs
        conApp =
            foldl
                (\acc (vis, v, _) -> Application vis acc (applyRefinements allRefs (Variable v)))
                (Variable con)
                binders
        (refContext, branchExpected) = refineTarget elabTarget whnfTargetType conApp (fmap (applyRefinements allRefs) <$> mMotive) (applyRefinements allRefs expType) nestedContext
    checkAndRebuildBranch synthesizeElab' checkElab' checkWheres' refContext branchExpected (checkedPattern con parameterCount binders nestedPatterns) rhss wheres

{- | what a branch knows of the matched value: the context of the branch and the type it has to give.
a variable of the function is the constructor of the branch, in the context and in the type. a name of the
module keeps its definition: a branch only assumes that the name has the constructor, and a run, or a proof
by computation, must not believe it. there the type is the written motive at the constructor, or without a
motive the expected type with the constructor for the name.
-}
refineTarget :: Expression -> Expression -> Expression -> Maybe (Identifier, Expression) -> Expression -> Context -> (Context, Expression)
refineTarget target targetType value motive expected context = case target of
    Variable name
        | isLocalVariable context name -> (extendContextDefinition name targetType value context, substitute name value (stated expected))
        | otherwise -> (context, stated (substitute name value expected))
    _ -> (context, stated expected)
  where
    stated unwritten = maybe unwritten (\(variable, result) -> substitute variable value result) motive

-- | tell whether a name is a variable of the function that is checked, and not a definition of the module or the one that is checked.
isLocalVariable :: Context -> Identifier -> Bool
isLocalVariable context name = name `elem` contextLocals context && Set.notMember name (contextActiveDefinitions context)

checkGuardedRhss ::
    (Context -> Expression -> Elab (Expression, Expression)) ->
    (Context -> Expression -> Expression -> Elab Expression) ->
    Context ->
    Expression ->
    [GuardedRhs] ->
    Elab [GuardedRhs]
checkGuardedRhss _ _ _ _ [] = pure [GuardedRhs [] (Hole Nothing)]
checkGuardedRhss synthesizeElab' checkElab' context expected rhss =
    mapM (checkOneGuardedRhs synthesizeElab' checkElab' context expected) rhss

checkOneGuardedRhs ::
    (Context -> Expression -> Elab (Expression, Expression)) ->
    (Context -> Expression -> Expression -> Elab Expression) ->
    Context ->
    Expression ->
    GuardedRhs ->
    Elab GuardedRhs
checkOneGuardedRhs synthesizeElab' checkElab' context expected (GuardedRhs guards body) = do
    (elaboratedGuards, bodyContext) <-
        foldM (checkGuard synthesizeElab' checkElab') ([], context) guards
    elaboratedBody <- checkElab' bodyContext body expected
    pure (GuardedRhs elaboratedGuards elaboratedBody)

checkGuard ::
    (Context -> Expression -> Elab (Expression, Expression)) ->
    (Context -> Expression -> Expression -> Elab Expression) ->
    ([Guard], Context) ->
    Guard ->
    Elab ([Guard], Context)
checkGuard _ checkElab' (guards, guardContext) (BoolGuard expression) = do
    elaboratedGuard <- checkElab' guardContext expression (Variable (Identifier "Bool"))
    pure (guards ++ [BoolGuard elaboratedGuard], guardContext)
checkGuard synthesizeElab' _ (guards, guardContext) (PatGuard pattern expression) = do
    (elaboratedExpression, expressionType) <- synthesizeElab' guardContext expression
    (patternContext, _, checked) <- bindNestedPattern guardContext pattern expressionType
    pure (guards ++ [PatGuard checked elaboratedExpression], patternContext)

{- | brings the variables of a pattern for a field or for a guard into scope.
returns what the match shows about the variables of the indices, and the pattern with a variable for
every field, see checkedPattern.
-}
bindNestedPattern :: Context -> Pattern -> Expression -> Elab (Context, [(Identifier, Expression)], Pattern)
bindNestedPattern context pattern ty = do
    inferredType <- inferMetaTargetType context ty [CaseBranch (inferencePattern pattern) [] []]
    bindPattern context pattern inferredType

{- | binds the fields of a pattern after its target type is known.
the returned context includes every binder and the returned pattern names every field.
-}
bindPattern :: Context -> Pattern -> Expression -> Elab (Context, [(Identifier, Expression)], Pattern)
bindPattern context pattern ty = case normalizePattern pattern of
    PatVar name -> pure (extendContextType name ty context, [], PatVar name)
    PatAs name inner -> do
        (innerContext, refinements, checked) <- bindNestedPattern (extendContextType name ty context) inner ty
        pure (innerContext, refinements, PatAs name checked)
    PatLit literal -> do
        effectiveLiteral <- normalizeLiteralPattern context literal ty
        pure (context, [], PatLit effectiveLiteral)
    PatCon (Identifier "Refl") children -> do
        let wTy = weakHeadNormalType context ty
        case unfoldApp wTy of
            (Identity, [(_, typeA), (_, lhs), (_, rhs)])
                | length children == 0 || length children == 2 -> do
                    res <- unifyIdentityEnds context typeA lhs rhs
                    case res of
                        AbsurdClash -> throwError (TypeMismatch lhs rhs)
                        StuckUnify l r -> throwError (DependentEliminationFailed l r)
                        Unified refs -> do
                            let unifiedA = applyRefinements refs typeA
                                unifiedX = applyRefinements refs lhs
                            (ctx1, refs1, checked) <- case children of
                                [pA, pX] -> do
                                    (c1, r1, checkedA) <- bindReflexivityField context (Universe TypeLevel) unifiedA pA
                                    (c2, r2, checkedX) <- bindReflexivityField c1 unifiedA unifiedX pX
                                    pure (c2, r1 ++ r2, [checkedA, checkedX])
                                _ -> pure (context, [], [])
                            pure (applyRefinementsToContext refs ctx1, refs ++ refs1, PatCon (Identifier "Refl") checked)
                | otherwise ->
                    throwError (ArityMismatch (Identifier "Refl") 2 (length children))
            _ -> throwError (CannotMatchOnNonDataType ty)
    PatCon con allChildren -> do
        let children = explicitPatterns allChildren
            wTy = weakHeadNormalType context ty
            (typeHead, typeArgs) = unfoldApp wTy
        dataName <- case typeHead of
            Variable name -> pure name
            _ -> throwError (CannotMatchOnNonDataType ty)
        dataInfo <- maybe (throwError (CannotMatchOnNonDataType ty)) pure (Map.lookup dataName (contextData context))
        localConType <- maybe (throwError (UnknownConstructor dataName con)) pure (lookup con (dataConstructors dataInfo))
        let fullConType = constructorFullType dataInfo localConType
            parameterCount = length (usedDataParameters dataInfo localConType)
        names <- argumentVariables "_nested" children
        (binders, impBinders, conReturnType) <- peelConstructorBranchArgs context con (replicate parameterCount Nothing ++ map Just (hiddenPatternNames allChildren)) names fullConType
        let explicitBinders = [(v, cty) | (Explicit, v, cty) <- binders]
            extContext = foldr (\(v, cty) ctx -> extendContextType v cty ctx) context (impBinders ++ explicitBinders)
            (_, conReturnArgs) = unfoldApp conReturnType
            impSet = Set.fromList (map fst impBinders)
        refs <-
            if length conReturnArgs == length typeArgs
                then do
                    res <- unifyDependentIndices extContext impSet (argumentEquations extContext (Just (dataKind dataInfo)) conReturnArgs (map snd typeArgs))
                    case res of
                        AbsurdClash -> throwError (TypeMismatch conReturnType wTy)
                        StuckUnify l r -> throwError (DependentEliminationFailed l r)
                        Unified rfs -> pure rfs
                else pure []
        let refinedExt = applyRefinementsToContext refs extContext
            refinedChildTypes = [applyRefinements refs cty | (_, cty) <- explicitBinders]
        (finalCtx, childRefs, checkedChildren) <- bindNestedPatterns refinedExt refs children refinedChildTypes
        pure (finalCtx, childRefs, checkedPattern con parameterCount binders checkedChildren)
    other -> pure (context, [], other)

-- | binds the patterns of several fields from left to right. what a match shows is used in the types of the later fields.
bindNestedPatterns :: Context -> [(Identifier, Expression)] -> [Pattern] -> [Expression] -> Elab (Context, [(Identifier, Expression)], [Pattern])
bindNestedPatterns context known patterns types = foldM bindOne (context, known, []) (zip patterns types)
  where
    bindOne (current, refinements, earlier) (pattern, ty) = do
        (extended, found, checked) <- bindNestedPattern current pattern (applyRefinements refinements ty)
        pure (extended, refinements ++ found, earlier ++ [checked])

-- | binds the pattern of a field of reflexivity, whose value is known: a variable stands for that value.
bindReflexivityField :: Context -> Expression -> Expression -> Pattern -> Elab (Context, [(Identifier, Expression)], Pattern)
bindReflexivityField context fieldType value pattern = case pattern of
    PatVar name -> pure (extendContextDefinition name fieldType value context, [], pattern)
    _ -> bindNestedPattern context pattern fieldType

{- | peels constructor arguments and gives every hidden binder a variable of its own.
a pattern that was checked before has names for its hidden fields already, which are given in the
order of the binders; nothing stands for a binder without one.
-}
peelConstructorBranchArgs ::
    Context ->
    Identifier ->
    [Maybe Identifier] ->
    [Identifier] ->
    Expression ->
    Elab ([(Visibility, Identifier, Expression)], [(Identifier, Expression)], Expression)
peelConstructorBranchArgs ctx conName givenNames explicitVars conExpr =
    go [] [] givenNames explicitVars conExpr
  where
    go binders impBinders given vars expr = do
        let wTy = weakHeadNormalType ctx expr
        case (wTy, vars) of
            (Pi visibility param dom codom, _) | visibility /= Explicit -> do
                hidden <- maybe (freshLocal param) pure (join (listToMaybe given))
                go ((visibility, hidden, dom) : binders) ((hidden, dom) : impBinders) (drop 1 given) vars (substitute param (Variable hidden) codom)
            (Pi _ param dom codom, v : vs) ->
                go ((Explicit, v, dom) : binders) impBinders given vs (substitute param (Variable v) codom)
            (Pi{}, []) ->
                let extra = countExplicitPi wTy
                 in throwError (ArityMismatch conName (length explicitVars + extra) (length explicitVars))
            (_, []) ->
                pure (reverse binders, reverse impBinders, wTy)
            (other, _ : _) ->
                throwError (ExpectedFunctionType other)

    countExplicitPi expr = case weakHeadNormalType ctx expr of
        Pi Explicit _ _ codom -> 1 + countExplicitPi codom
        Pi _ _ _ codom -> countExplicitPi codom
        _ -> 0
