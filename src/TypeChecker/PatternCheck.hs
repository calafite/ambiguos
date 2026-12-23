{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-11-16
-- modified: 2026-12-23

module TypeChecker.PatternCheck (
    checkCaseBranches,
    isConNonAbsurd,
    isIdentityReflPossible,
    IndexUnifyResult (..),
    unifyDependentIndices,
) where

import AST (
    CaseBranch (..),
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
 )
import Control.Monad (filterM, foldM)
import Control.Monad.State.Strict (get, put)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import qualified Data.Text as Text
import Evaluation (Environment, Neutral (..), Value (..), areDefinitionallyEqual, evaluate, insertWheres, unwrapGlued)
import Evaluation.Value (insertVar)
import PatternMatch (normalizePattern)
import Pretty (prettyPrimType)
import Substitution (alphaEquivalent, freeVariables, freshLocalIdentifier, patternBindings, statementBindings, substitute, substituteBranch)
import TypeChecker.Irrelevance (isPropConstructor, isProposition)
import TypeChecker.Meta (freshNamedMeta, orderedMetaIds, stripLocated, unfoldApp, zonk)
import TypeChecker.Types (
    Context (..),
    DataInfo (..),
    Elab,
    TypeError (..),
    catchElab,
    extendContextDefinition,
    extendContextType,
    resolveAlias,
    throwError,
    typeConstructorContext,
    weakHeadNormalType,
 )
import TypeChecker.Unify (interchangeableProofs, unify)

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
    let branches = map (resolveBranchAliases context) sourceBranches
    zonkedTargetType <- zonk whnfTargetType
    inferredTargetType <- inferMetaTargetType context zonkedTargetType branches
    let targetType = weakHeadNormalType context inferredTargetType
    case targetType of
        PrimType pt -> checkPrimitiveCaseBranches synthesizeElab' checkElab' checkWheres' context elabTarget pt expType mMotive branches
        _
            | (Identity, [(_, typeA), (_, lhs), (_, rhs)]) <- unfoldApp targetType ->
                checkIdentityCaseBranches synthesizeElab' checkElab' checkWheres' context elabTarget targetType typeA lhs rhs expType mMotive branches
            | (Quotient QuotientType, _) <- unfoldApp targetType ->
                checkClassCaseBranches synthesizeElab' checkElab' checkWheres' context elabTarget targetType expType mMotive branches
            | otherwise ->
                checkDataCaseBranches synthesizeElab' checkElab' checkWheres' context elabTarget targetType expType mMotive branches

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
    let (effectivePattern, branchContext) = case pattern of
            PatVar name -> (PatVar name, extendContextType name (PrimType primitiveType) context)
            PatAs name _ -> (PatVar name, extendContextType name (PrimType primitiveType) context)
            PatWild -> (PatWild, context)
            PatLit (LitInt number) | primitiveType == PTInt -> (PatLit (LitInt number), context)
            PatLit (LitInt number) | primitiveType == PTFloat -> (PatLit (LitFloat (fromIntegral number)), context)
            PatLit literal -> (PatLit literal, context)
            _ -> (pattern, context)
    case effectivePattern of
        PatLit literal
            | literalPrimitiveType literal /= Just primitiveType ->
                throwError (TypeMismatch (PrimType primitiveType) (literalExpressionType literal))
        PatCon _ _ -> throwError (CannotMatchOnNonDataType (PrimType primitiveType))
        _ -> pure ()
    let branchExpected = case mMotive of
            Just (mv, elabMtype) -> case effectivePattern of
                PatLit literal -> substitute mv (Literal literal) elabMtype
                _ -> substitute mv elabTarget elabMtype
            Nothing -> expected
    checkAndRebuildBranch synthesizeElab' checkElab' checkWheres' branchContext branchExpected effectivePattern rhss wheres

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
    let branchConstructors =
            [ c
            | branch@(CaseBranch (PatCon c subPatterns) _ _) <- branches
            , all (isIrrefutableInContext context) subPatterns
            , hasUnconditionalRhs context branch
            ]
        hasDefault = hasDefaultPattern context branches
        missingConstructors =
            filter (`notElem` branchConstructors) expectedNonAbsurd
        effectiveBranches =
            if hasDefault && null missingConstructors && not (null branchConstructors) && dataTypeName /= Identifier "Void"
                then filter (not . isWildBranch) branches
                else branches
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
                effectiveBranches
  where
    isWildBranch (CaseBranch PatWild _ _) = True
    isWildBranch _ = False

data IndexUnifyResult
    = Unified ![(Identifier, Expression)]
    | AbsurdClash
    | StuckUnify !Expression !Expression
    deriving (Eq, Show)

constructorFullType :: DataInfo -> Expression -> Expression
constructorFullType dataInfo localConType =
    foldr (\(_, p, ty) codom -> Pi Implicit p ty codom) localConType usedParams
  where
    usedParams = snd (foldr step (freeVariables localConType, []) (dataParams dataInfo))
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

isCanonicalHead :: Context -> Expression -> Bool
isCanonicalHead ctx expr = case stripLocated expr of
    Literal _ -> True
    PrimType _ -> True
    VoidType -> True
    Identity -> True
    Reflexivity -> True
    Universe _ -> True
    Variable v -> isDataConstructor ctx v || isDataTypeName ctx v
    _ -> False

{- | tell whether an expression head forms a type.

a type former is not injective in a theory without an axiom that says so, and
two different types can be equal to a reasoner who is given a proof. a clash
between two types therefore never shows that a match is impossible, and two
types with the same head are never compared by their arguments; the
unification is only stuck. a name that is both a type and a constructor is
read as the constructor, as elsewhere in this module.
-}
isTypeFormer :: Context -> Expression -> Bool
isTypeFormer ctx expr = case stripLocated expr of
    PrimType _ -> True
    VoidType -> True
    Identity -> True
    Quotient QuotientType -> True
    Universe _ -> True
    Pi{} -> True
    Variable v -> isDataTypeName ctx v && not (isDataConstructor ctx v)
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
        let varTy = Map.findWithDefault (Universe (UFixed (-1))) var (contextTypes ctx)
            ctxWithDef = extendContextDefinition var varTy term ctx
            updatedTypes =
                Map.mapWithKey
                    (\k ty -> if k == var then ty else substitute var term ty)
                    (contextTypes ctxWithDef)
         in ctxWithDef{contextTypes = updatedTypes}

occursRigidlyUnderConstructor :: Context -> Identifier -> Expression -> Bool
occursRigidlyUnderConstructor context v expr =
    let (hd, args) = unfoldApp (weakHeadNormalType context expr)
        isRigidCon = case hd of
            Variable c -> isDataConstructor context c
            Reflexivity -> True
            _ -> False
     in isRigidCon
            && any
                ( \(vis, arg) ->
                    vis == Explicit
                        && ( stripLocated (weakHeadNormalType context arg) == Variable v
                                || occursRigidlyUnderConstructor context v arg
                           )
                )
                args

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

expandStringLit :: Bool -> Text.Text -> Expression
expandStringLit includeChar s = case Text.uncons s of
    Nothing -> withChar (Variable (Identifier "[]"))
    Just (ch, strRest) ->
        Application
            Explicit
            (Application Explicit (withChar (Variable (Identifier ":"))) (Literal (LitChar ch)))
            (Literal (LitString strRest))
  where
    withChar conExpr =
        if includeChar
            then Application Implicit conExpr (PrimType PTChar)
            else conExpr

{- | solve the equations between the indices of a constructor and the indices of
the type being matched, giving the variables they refine.

a variable that can be refined is replaced by the other side, and the
constructors of data are taken apart because they are injective and disjoint.
a type former is never taken apart, since that is an assumption the theory does
not make, so an equation between two different types is stuck. a clash between
constructors of data is absurd, and a clash that involves proofs or types never
is. the result lists the refinements, or says that the match is impossible, or
returns the equation it could not solve.
-}
unifyDependentIndices ::
    Context ->
    Set.Set Identifier ->
    [(Expression, Expression)] ->
    Elab IndexUnifyResult
unifyDependentIndices context impVars = go []
  where
    go subst [] = pure (Unified subst)
    go subst ((t0, u0) : rest) = do
        zt <- zonk (applyRefinements subst t0)
        zu <- zonk (applyRefinements subst u0)
        let t = weakHeadNormalType context zt
            u = weakHeadNormalType context zu
        if alphaEquivalent t u
            then go subst rest
            else case (t, u) of
                (Variable v, MetaVar _)
                    | Set.member v impVars -> bindVar v u subst rest
                (MetaVar _, Variable v)
                    | Set.member v impVars -> bindVar v t subst rest
                (MetaVar _, _) -> tryMeta t u subst rest
                (_, MetaVar _) -> tryMeta t u subst rest
                (Variable v1, Variable v2)
                    | isRefinableVar context impVars v1 && isRefinableVar context impVars v2 ->
                        if Set.member v1 impVars && Set.notMember v2 impVars
                            then bindVar v1 (Variable v2) subst rest
                            else
                                if Set.member v2 impVars && Set.notMember v1 impVars
                                    then bindVar v2 (Variable v1) subst rest
                                    else bindVar v1 (Variable v2) subst rest
                (Variable v, _)
                    | isRefinableVar context impVars v -> bindVar v u subst rest
                (_, Variable v)
                    | isRefinableVar context impVars v -> bindVar v t subst rest
                _ -> do
                    proofs <- interchangeableProofs context t u
                    if proofs then go subst rest else decomposeHeads t u subst rest

    tryMeta t u subst rest = do
        ok <- catchElab (unify context t u >> pure True) (const (pure False))
        if ok
            then go subst rest
            else pure (StuckUnify t u)

    bindVar v term subst rest
        | Set.member v (freeVariables term) =
            if occursRigidlyUnderConstructor context v term && not (isProofHead context term)
                then pure AbsurdClash
                else pure (StuckUnify (Variable v) term)
        | otherwise =
            let subst' = [(k, substitute v term val) | (k, val) <- subst] ++ [(v, term)]
             in go subst' rest

    decomposeHeads t u subst rest =
        let (h1, args1) = unfoldApp t
            (h2, args2) = unfoldApp u
         in case (h1, h2) of
                (MetaVar _, _) -> tryMeta t u subst rest
                (_, MetaVar _) -> tryMeta t u subst rest
                _
                    | isTypeFormer context h1 || isTypeFormer context h2 ->
                        settleTypeFormers t u subst rest
                (Literal (LitString s), Variable c)
                    | null args1 && isListConstructor context c ->
                        go subst ((expandStringLit (any ((== Implicit) . fst) args2) s, u) : rest)
                (Variable c, Literal (LitString s))
                    | null args2 && isListConstructor context c ->
                        go subst ((t, expandStringLit (any ((== Implicit) . fst) args1) s) : rest)
                (Literal (LitFloat a), Literal (LitFloat b))
                    | (isNaN a && isNaN b) || a == b -> go subst rest
                    | otherwise -> pure AbsurdClash
                (Literal l1, Literal l2)
                    | l1 == l2 -> go subst rest
                    | otherwise -> pure AbsurdClash
                (Reflexivity, Reflexivity)
                    | length args1 == length args2 ->
                        go subst (zip (map snd args1) (map snd args2) ++ rest)
                    | otherwise -> pure AbsurdClash
                (Variable c1, Variable c2)
                    | isDataConstructor context c1 && isDataConstructor context c2 ->
                        if resolveAlias context c1 == resolveAlias context c2
                            && length args1 == length args2
                            && and (zipWith (\(v1, _) (v2, _) -> v1 == v2) args1 args2)
                            then
                                if isProofHead context t
                                    then decomposeCautiously t u subst (zip (map snd args1) (map snd args2)) rest
                                    else go subst (zip (map snd args1) (map snd args2) ++ rest)
                            else
                                if isProofHead context t || isProofHead context u
                                    then pure (StuckUnify t u)
                                    else pure AbsurdClash
                _
                    | areDefinitionallyEqual (contextEnv (typeConstructorContext context)) t u ->
                        go subst rest
                    | isCanonicalHead context h1 && isCanonicalHead context h2 && not (isProofHead context t || isProofHead context u) ->
                        pure AbsurdClash
                    | otherwise ->
                        pure (StuckUnify t u)

    {- | settle an equation in which at least one side is a type former.

    a type former is neither injective nor disjoint from another one, so the
    equation is never taken apart to refine a variable, however many
    arguments the two sides share. it holds only when both sides are
    definitionally equal. a side that still holds an unsolved metavariable is
    handed to ordinary unification, which may solve the metavariable but never
    refines a variable, because that is inference and not an assumption.
    anything else is stuck. -}
    settleTypeFormers t u subst rest
        | areDefinitionallyEqual (contextEnv (typeConstructorContext context)) t u = go subst rest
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
    | otherwise = unifyDependentIndices context Set.empty [(lhs, rhs)]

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
branch, while the pattern itself becomes a wildcard. the argument is written
into the branch where the variable is used, so an end that is never read is
never computed and one that is read is computed where it is read, as the
reference checker does. a pattern that matches deeper than a variable or a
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
    wildcardBranch = branch{branchPattern = PatWild}
    renamed typeName endName = renameField typeName typeSlot (renameField endName endSlot wildcardBranch)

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
    endsAgree = areDefinitionallyEqual (contextEnv (typeConstructorContext context)) lhs rhs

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
                branches
        hasDefault = hasDefaultPattern context branches
        effectiveBranches =
            if hasDefault && hasReflBranch
                then filter (not . isWildBranch) branches
                else branches
    if reflPossible && not hasReflBranch && not hasDefault
        then throwError (NonExhaustivePatternMatch (Identifier "Id") [Identifier "Refl"])
        else map (canonicalReflexivityBranch context lhs rhs) <$> traverse checkIdBranch effectiveBranches
  where
    isWildBranch (CaseBranch PatWild _ _) = True
    isWildBranch _ = False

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
                        kindA <- catchElab (snd <$> synthesizeElab' context unifiedA) (const (pure (Universe (UFixed (-1)))))
                        extCtx <- case argPatterns of
                            [pA, pX] -> do
                                ctx1 <- case pA of
                                    PatVar vA -> pure (extendContextDefinition vA kindA unifiedA context)
                                    _ -> fst <$> bindNestedPattern context pA kindA
                                case pX of
                                    PatVar vX -> pure (extendContextDefinition vX unifiedA unifiedX ctx1)
                                    _ -> fst <$> bindNestedPattern ctx1 pX unifiedA
                            _ -> pure context
                        let refinedCtx = applyRefinementsToContext refinements extCtx
                            (refContext, branchExpected) =
                                case (elabTarget, mMotive) of
                                    (Variable targetVar, Just (mv, mtype)) ->
                                        ( extendContextDefinition targetVar whnfTargetType conApp refinedCtx
                                        , substitute targetVar conApp (substitute mv conApp (applyRefinements refinements mtype))
                                        )
                                    (Variable targetVar, Nothing) ->
                                        ( extendContextDefinition targetVar whnfTargetType conApp refinedCtx
                                        , substitute targetVar conApp (applyRefinements refinements expType)
                                        )
                                    (_, Just (mv, mtype)) ->
                                        (refinedCtx, substitute mv conApp (applyRefinements refinements mtype))
                                    _ ->
                                        (refinedCtx, applyRefinements refinements expType)
                        rebuilt <- rebuildWith origPat refContext branchExpected rhss wheres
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
                unifyRes <- unifyDependentIndices context Set.empty (zip cargs allTargetArgs)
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
checkBranch synthesizeElab' checkElab' checkWheres' context elabTarget dataInfo paramArgs indexArgs dataTypeName whnfTargetType mMotive expType (CaseBranch pat rhss wheres) = do
    let (con, argPatterns, vars) = branchPatternInfo context pat
    if con == Identifier "_"
        then case pat of
            PatAs name inner -> do
                let context' = extendContextType name whnfTargetType context
                branch <- checkBranch synthesizeElab' checkElab' checkWheres' context' elabTarget dataInfo paramArgs indexArgs dataTypeName whnfTargetType mMotive expType (CaseBranch inner rhss wheres)
                pure branch{branchPattern = pat}
            _ -> do
                case pat of
                    PatLit literal -> checkLiteralPattern context literal whnfTargetType
                    _ -> pure ()
                let extContext = case pat of
                        PatVar v -> extendContextType v whnfTargetType context
                        _ -> context
                    branchExpected = case mMotive of
                        Just (mv, mtype) -> substitute mv elabTarget mtype
                        Nothing -> expType
                checkAndRebuildBranch synthesizeElab' checkElab' checkWheres' extContext branchExpected pat rhss wheres
        else do
            checked <- checkConstructorBranch synthesizeElab' checkElab' checkWheres' context elabTarget dataInfo paramArgs indexArgs dataTypeName whnfTargetType mMotive expType con argPatterns vars rhss wheres
            pure checked{branchPattern = pat}

branchPatternInfo :: Context -> Pattern -> (Identifier, [Pattern], [Identifier])
branchPatternInfo context pattern = case pattern of
    PatCon constructor patterns ->
        let used = Set.fromList (contextLocals context ++ concatMap patternBindings patterns)
         in (constructor, patterns, allocateArgs used 0 patterns)
    PatVar _ -> (Identifier "_", [], [])
    PatAs _ _ -> (Identifier "_", [], [])
    _ -> (Identifier "_", [], [])
  where
    allocateArgs :: Set.Set Identifier -> Int -> [Pattern] -> [Identifier]
    allocateArgs _ _ [] = []
    allocateArgs used index (child : rest) =
        let name = case child of
                PatVar sourceName -> sourceName
                _ -> freshLocalIdentifier (Identifier ("_pat" <> Text.pack (show index))) used
         in name : allocateArgs (Set.insert name used) (index + 1) rest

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
    [Identifier] ->
    [GuardedRhs] ->
    [Statement] ->
    Elab CaseBranch
checkConstructorBranch synthesizeElab' checkElab' checkWheres' context elabTarget dataInfo _paramArgs _indexArgs dataTypeName whnfTargetType mMotive expType con argPatterns vars rhss wheres = do
    localConType <-
        case lookup con (dataConstructors dataInfo) of
            Just ty -> pure ty
            Nothing -> throwError (UnknownConstructor dataTypeName con)
    let fullConType = constructorFullType dataInfo localConType
    (binders, impBinders, conReturnType) <- peelConstructorBranchArgs context con vars fullConType
    let explicitBinders = [(v, ty) | (Explicit, v, ty) <- binders]
        extContext =
            foldr (\(v, ty) ctx -> extendContextType v ty ctx) context (impBinders ++ explicitBinders)
        (_, conReturnArgs) = unfoldApp conReturnType
        (_, targetTypeArgs) = unfoldApp whnfTargetType
        impSet = Set.fromList (map fst impBinders)
    refinements <-
        if length conReturnArgs == length targetTypeArgs
            then do
                res <- unifyDependentIndices extContext impSet (zip (map snd conReturnArgs) (map snd targetTypeArgs))
                case res of
                    AbsurdClash -> throwError (TypeMismatch conReturnType whnfTargetType)
                    StuckUnify l r -> throwError (DependentEliminationFailed l r)
                    Unified refs -> pure refs
            else pure []
    let refinedExtContext = applyRefinementsToContext refinements extContext
        refinedExplicitTypes = [applyRefinements refinements ty | (_, ty) <- explicitBinders]
    (nestedContext, nestedRefs) <-
        foldM
            ( \(ctx, accRefs) (pat, ty) -> do
                (ctx', refs') <- bindNestedPattern ctx pat (applyRefinements accRefs ty)
                pure (ctx', accRefs ++ refs')
            )
            (refinedExtContext, [])
            (zip argPatterns refinedExplicitTypes)
    let allRefs = refinements ++ nestedRefs
        conApp =
            foldl
                (\acc (vis, v, _) -> Application vis acc (applyRefinements allRefs (Variable v)))
                (Variable con)
                binders
        refinedExp = applyRefinements allRefs expType
        (refContext, branchExpected) =
            case (elabTarget, mMotive) of
                (Variable targetVar, Just (mv, mtype)) ->
                    let refinedMotive = applyRefinements allRefs mtype
                     in ( extendContextDefinition targetVar whnfTargetType conApp nestedContext
                        , substitute targetVar conApp (substitute mv conApp refinedMotive)
                        )
                (Variable targetVar, Nothing) ->
                    ( extendContextDefinition targetVar whnfTargetType conApp nestedContext
                    , substitute targetVar conApp refinedExp
                    )
                (_, Just (mv, mtype)) ->
                    (nestedContext, substitute mv conApp (applyRefinements allRefs mtype))
                _ -> (nestedContext, refinedExp)
    checkAndRebuildBranch synthesizeElab' checkElab' checkWheres' refContext branchExpected (PatCon con (map PatVar vars)) rhss wheres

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
    (patternContext, _) <- bindNestedPattern guardContext pattern expressionType
    pure (guards ++ [PatGuard pattern elaboratedExpression], patternContext)

bindNestedPattern :: Context -> Pattern -> Expression -> Elab (Context, [(Identifier, Expression)])
bindNestedPattern context pattern ty = case normalizePattern pattern of
    PatVar name -> pure (extendContextType name ty context, [])
    PatAs name inner -> bindNestedPattern (extendContextType name ty context) inner ty
    PatLit literal -> do
        checkLiteralPattern context literal ty
        pure (context, [])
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
                            (ctx1, refs1) <- case children of
                                [pA, pX] -> do
                                    (c1, r1) <- case pA of
                                        PatVar vA -> pure (extendContextDefinition vA (Universe (UFixed (-1))) unifiedA context, [])
                                        _ -> bindNestedPattern context pA (Universe (UFixed (-1)))
                                    (c2, r2) <- case pX of
                                        PatVar vX -> pure (extendContextDefinition vX unifiedA unifiedX c1, [])
                                        _ -> bindNestedPattern c1 pX unifiedA
                                    pure (c2, r1 ++ r2)
                                _ -> pure (context, [])
                            pure (applyRefinementsToContext refs ctx1, refs ++ refs1)
                | otherwise ->
                    throwError (ArityMismatch (Identifier "Refl") 2 (length children))
            _ -> throwError (CannotMatchOnNonDataType ty)
    PatCon con children -> do
        let wTy = weakHeadNormalType context ty
            (typeHead, typeArgs) = unfoldApp wTy
        dataName <- case typeHead of
            Variable name -> pure name
            _ -> throwError (CannotMatchOnNonDataType ty)
        dataInfo <- maybe (throwError (CannotMatchOnNonDataType ty)) pure (Map.lookup dataName (contextData context))
        localConType <- maybe (throwError (UnknownConstructor dataName con)) pure (lookup con (dataConstructors dataInfo))
        let fullConType = constructorFullType dataInfo localConType
            names = allocateNestedNames context children
        (binders, impBinders, conReturnType) <- peelConstructorBranchArgs context con names fullConType
        let explicitBinders = [(v, cty) | (Explicit, v, cty) <- binders]
            extContext = foldr (\(v, cty) ctx -> extendContextType v cty ctx) context (impBinders ++ explicitBinders)
            (_, conReturnArgs) = unfoldApp conReturnType
            impSet = Set.fromList (map fst impBinders)
        refs <-
            if length conReturnArgs == length typeArgs
                then do
                    res <- unifyDependentIndices extContext impSet (zip (map snd conReturnArgs) (map snd typeArgs))
                    case res of
                        AbsurdClash -> throwError (TypeMismatch conReturnType wTy)
                        StuckUnify l r -> throwError (DependentEliminationFailed l r)
                        Unified rfs -> pure rfs
                else pure []
        let refinedExt = applyRefinementsToContext refs extContext
            refinedChildTypes = [applyRefinements refs cty | (_, cty) <- explicitBinders]
        (finalCtx, childRefs) <-
            foldM
                ( \(ctx, accRefs) (child, childType) -> do
                    (ctx', r') <- bindNestedPattern ctx child (applyRefinements accRefs childType)
                    pure (ctx', accRefs ++ r')
                )
                (refinedExt, refs)
                (zip children refinedChildTypes)
        pure (finalCtx, childRefs)
    PatWild -> pure (context, [])
    _ -> pure (context, [])

-- | allocates typed identities distinct from context and source-pattern binders.
allocateNestedNames :: Context -> [Pattern] -> [Identifier]
allocateNestedNames context children = go used 0
  where
    count = length children
    used = Set.fromList (contextLocals context ++ concatMap patternBindings children)
    go _ index | index >= count = []
    go currentUsed index =
        let name = freshLocalIdentifier (Identifier ("_nested" <> Text.pack (show index))) currentUsed
         in name : go (Set.insert name currentUsed) (index + 1)

-- | peels constructor arguments and gives hidden binders fresh local identities.
peelConstructorBranchArgs ::
    Context ->
    Identifier ->
    [Identifier] ->
    Expression ->
    Elab ([(Visibility, Identifier, Expression)], [(Identifier, Expression)], Expression)
peelConstructorBranchArgs ctx conName explicitVars conExpr =
    go (Set.fromList (contextLocals ctx ++ explicitVars)) [] [] explicitVars conExpr
  where
    go used binders impBinders vars expr = do
        let wTy = weakHeadNormalType ctx expr
        case (wTy, vars) of
            (Pi Implicit param dom codom, _) ->
                let impVar = freshLocalIdentifier param used
                    used' = Set.insert impVar used
                 in go used' ((Implicit, impVar, dom) : binders) ((impVar, dom) : impBinders) vars (substitute param (Variable impVar) codom)
            (Pi Instance param dom codom, _) ->
                let instVar = freshLocalIdentifier param used
                    used' = Set.insert instVar used
                 in go used' ((Instance, instVar, dom) : binders) ((instVar, dom) : impBinders) vars (substitute param (Variable instVar) codom)
            (Pi Explicit param dom codom, v : vs) ->
                go used ((Explicit, v, dom) : binders) impBinders vs (substitute param (Variable v) codom)
            (Pi Explicit _ _ _, []) ->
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
