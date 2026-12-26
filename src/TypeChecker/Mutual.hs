{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-11-29
-- modified: 2026-12-26

module TypeChecker.Mutual (
    ElabOps (..),
    DefinitionItem,
    checkMutualDefinitionsElab,
    checkWhereBlockElab,
    elaborateDeclaredTypeWith,
    elaborateSignatureWith,
    generalizeType,
    freeTypeVariables,
    finishElaborationWith,
    finishElaborationStrictWith,
    groupMutualStatements,
    StatementGroup (..),
    checkPartialWitness,
    settledPartialWitness,
) where

import AST (
    CaseBranch (..),
    Clause (..),
    Expression (..),
    Fixity (..),
    Guard (..),
    GuardedRhs (..),
    Identifier (..),
    Statement (..),
    UniverseLevel (..),
    Visibility (..),
 )
import Control.Monad (foldM, forM_, unless, void, when)
import Control.Monad.State.Strict (get, gets, modify, put)
import Data.Char (isLower)
import Data.Graph (SCC (..), stronglyConnComp)
import qualified Data.List as List
import qualified Data.Map.Strict as Map
import qualified Data.Maybe as Maybe
import Data.Set (Set)
import qualified Data.Set as Set
import qualified Data.Text as Text
import Parser.Decl (groupStatements)
import PatternMatch (compileClauses)
import Pretty (prettyExpression, prettyIdentifier)
import SourceResolution (resolveStatements)
import Substitution (alphaEquivalent, freeVariables, freshLocalIdentifier, patternBindings, statementBindings, substitute)
import Substitution.FreeVariables (freeVariablesStmt)
import TypeChecker.Meta (
    freshMeta,
    generalizedKind,
    nameSignatureParameters,
    orderedMetaIds,
    readsDifferently,
    recordSolution,
    solvePattern,
    zonk,
 )
import TypeChecker.PatternCheck (hasNumericClausePatterns, inferClauseType, normalizeClausePatterns)
import TypeChecker.Termination (checkMutualTerminationElab, checkTerminationElab)
import TypeChecker.Types (
    Context (..),
    Elab,
    ElabState (..),
    MetaInfo (..),
    TypeDiagnostic (..),
    TypeError (..),
    UnivConstraint (..),
    catchElab,
    claimGlobalNames,
    definedAsTrue,
    definitionallyEqual,
    extendContextDefinition,
    extendContextMutualDefinitions,
    extendContextPartialDefinition,
    extendContextType,
    freshLocal,
    liftEither,
    localTrace,
    mergeRunFacts,
    recordPartialWitness,
    throwError,
    weakHeadNormalType,
 )
import TypeChecker.Unify (instanceReady, requireNoPendingInstances, resolveOrDeferInstance, solvePendingInstances, unify)
import TypeChecker.Universe (addUnivConstraint, extractUniverseLevel, freshUnivVar, isPropLevel, solveUnivConstraints, universeLevelToInt)

data ElabOps = ElabOps
    { opSynthesize :: Context -> Expression -> Elab (Expression, Expression)
    , opCheck :: Context -> Expression -> Expression -> Elab Expression
    , opCheckIsType :: Context -> Expression -> Elab (Expression, Expression)
    }

type DefinitionItem = (Bool, Identifier, Maybe Expression, Either Expression [Clause])

data StatementGroup
    = DataGroup [(Identifier, [(Visibility, Identifier, Expression)], Expression, [(Identifier, Expression)])]
    | DefinitionGroup [DefinitionItem]
    | SingleStatement Statement

{- | groups consecutive data and definition declarations into dependency-connected
components while preserving sequential scope across shadowing and interleaving.
-}
groupMutualStatements :: [Statement] -> [StatementGroup]
groupMutualStatements = groupRuns . groupStatements
  where
    groupRuns [] = []
    groupRuns (DataDeclaration name params univ cons _ : rest) =
        let (moreData, remaining) = spanData (Set.singleton name) rest
            run = (name, params, univ, cons) : moreData
         in map DataGroup (sccDataRun run) ++ groupRuns remaining
      where
        spanData names (DataDeclaration d p u cs _ : xs)
            | Set.notMember d names =
                let (ds, r) = spanData (Set.insert d names) xs
                 in ((d, p, u, cs) : ds, r)
        spanData _ xs = ([], xs)
    groupRuns stmts@(stmt : _)
        | isDefOrSig stmt =
            let (runStmts, remaining) = spanDefRun Set.empty stmts
                entries = attachSignatures runStmts
                leftovers = [SingleStatement s | Left s <- entries]
                items = [item | Right item <- entries]
             in leftovers ++ map DefinitionGroup (sccDefRun items) ++ groupRuns remaining
      where
        isDefOrSig (Definition{}) = True
        isDefOrSig (FunctionDefinition{}) = True
        isDefOrSig (FunctionClause{}) = True
        isDefOrSig (TypeSignature _ _) = True
        isDefOrSig _ = False

        spanDefRun :: Set Identifier -> [Statement] -> ([Statement], [Statement])
        spanDefRun seen (s : xs) = case defNameOf s of
            Just n
                | Set.member n seen -> ([], s : xs)
                | otherwise ->
                    let (ds, r) = spanDefRun (Set.insert n seen) xs
                     in (s : ds, r)
            Nothing -> case s of
                TypeSignature n _
                    | Set.member n seen -> ([], s : xs)
                    | otherwise ->
                        let (ds, r) = spanDefRun seen xs
                         in (s : ds, r)
                _ -> ([], s : xs)
        spanDefRun _ [] = ([], [])

        defNameOf (Definition _ n _ _) = Just n
        defNameOf (FunctionDefinition _ n _ _) = Just n
        defNameOf (FunctionClause (Clause n _ _ _)) = Just n
        defNameOf _ = Nothing

        attachSignatures :: [Statement] -> [Either Statement DefinitionItem]
        attachSignatures xs =
            let sigMap = Map.fromList [(n, ty) | TypeSignature n ty <- xs]
                defNames = Set.fromList (Maybe.mapMaybe defNameOf xs)
             in concatMap (convert sigMap defNames) xs
          where
            convert _ defNames s@(TypeSignature n _)
                | Set.member n defNames = []
                | otherwise = [Left s]
            convert sigMap _ (Definition isPartial n mTy body) =
                [Right (isPartial, n, maybe (Map.lookup n sigMap) Just mTy, Left body)]
            convert sigMap _ (FunctionDefinition isPartial n mTy clauses) =
                [Right (isPartial, n, maybe (Map.lookup n sigMap) Just mTy, Right clauses)]
            convert sigMap _ (FunctionClause c@(Clause n _ _ _)) =
                [Right (False, n, Map.lookup n sigMap, Right [c])]
            convert _ _ s = [Left s]

        sccDefRun :: [DefinitionItem] -> [[DefinitionItem]]
        sccDefRun items =
            let itemNodes =
                    [ (item, idx, depIndices)
                    | (idx, item@(_, _, mTy, body)) <- zip [0 :: Int ..] items
                    , let refs = withOperatorFunctions (defRefs mTy body)
                          depIndices =
                            [ j
                            | (j, (_, targetName, _, _)) <- zip [0 :: Int ..] items
                            , Set.member targetName refs
                            ]
                    ]
                sccs = stronglyConnComp itemNodes
             in map flattenOne sccs
          where
            flattenOne (AcyclicSCC item) = [item]
            flattenOne (CyclicSCC clique) = clique
            defRefs mTy (Left body) = Set.union (maybe Set.empty freeVariables mTy) (freeVariables body)
            defRefs mTy (Right clauses) =
                Set.unions
                    ( maybe Set.empty freeVariables mTy
                        : map (\c -> freeVariablesStmt (FunctionDefinition False (clauseName c) Nothing [c])) clauses
                    )
    groupRuns (stmt : rest) = SingleStatement stmt : groupRuns rest

-- | adds the functions that the operators among some names stand for, which the elaborator looks up when it reads the operator.
withOperatorFunctions :: Set Identifier -> Set Identifier
withOperatorFunctions names = Set.union names (Set.fromList [function | (operator, function) <- standsFor, Set.member operator names])
  where
    standsFor = [(Identifier "/=", Identifier "not"), (Identifier "++", Identifier "append")]

sccDataRun ::
    [(Identifier, [(Visibility, Identifier, Expression)], Expression, [(Identifier, Expression)])] ->
    [[(Identifier, [(Visibility, Identifier, Expression)], Expression, [(Identifier, Expression)])]]
sccDataRun decls =
    let conOwners =
            Map.fromList
                [ (cName, idx)
                | (idx, (_, _, _, cons)) <- zip [0 :: Int ..] decls
                , (cName, _) <- cons
                ]
        nameOwners =
            Map.fromList
                [ (dName, idx)
                | (idx, (dName, _, _, _)) <- zip [0 :: Int ..] decls
                ]
        nodes =
            [ (decl, idx, deps)
            | (idx, decl@(dName, params, univ, cons)) <- zip [0 :: Int ..] decls
            , let boundParams = Set.fromList (dName : [p | (_, p, _) <- params])
                  paramRefs = Set.unions [freeVariables ty | (_, _, ty) <- params]
                  univRefs = freeVariables univ
                  conRefs = Set.unions [freeVariables cTy | (_, cTy) <- cons]
                  allRefs = Set.difference (Set.unions [paramRefs, univRefs, conRefs]) boundParams
                  deps =
                    List.nub $
                        Maybe.mapMaybe (`Map.lookup` nameOwners) (Set.toList allRefs)
                            ++ Maybe.mapMaybe (`Map.lookup` conOwners) (Set.toList allRefs)
            ]
        sccs = stronglyConnComp nodes
     in map flattenOne sccs
  where
    flattenOne (AcyclicSCC d) = [d]
    flattenOne (CyclicSCC ds) = ds

checkWhereBlockElab :: ElabOps -> Context -> [Statement] -> Elab (Context, [Statement])
checkWhereBlockElab ops context rawStmts = do
    let groups = groupMutualStatements rawStmts
    outerPending <- gets pendingInstances
    modify (\s -> s{pendingInstances = []})
    let outerLocalMetas =
            Set.fromList $
                concatMap
                    (\ident -> maybe [] orderedMetaIds (Map.lookup ident (contextTypes context)))
                    (contextLocals context)
    (finalCtx, revStmts) <- go outerLocalMetas context [] groups
    wherePending <- gets pendingInstances
    modify (\s -> s{pendingInstances = outerPending ++ wherePending})
    pure (finalCtx, reverse revStmts)
  where
    go _ ctx acc [] = pure (ctx, acc)
    go outerMetas ctx acc (DefinitionGroup [item] : rest) = do
        (ctx', defs) <- checkDefGroupInWhere ops outerMetas ctx [item]
        let stmts' = [Definition isP name (Just ty) body | (isP, name, ty, body) <- defs]
        go outerMetas ctx' (reverse stmts' ++ acc) rest
    go outerMetas ctx acc (DefinitionGroup items : rest) = do
        (ctx', defs) <- checkDefGroupInWhere ops outerMetas ctx items
        let stmts' = [Definition isP name (Just ty) body | (isP, name, ty, body) <- defs]
        go outerMetas ctx' (reverse stmts' ++ acc) rest
    go outerMetas ctx acc (SingleStatement (FixityDeclaration assoc prec operators) : rest) =
        let ctx' = ctx{contextFixities = foldr (\op -> Map.insert op (Fixity assoc prec)) (contextFixities ctx) operators}
         in go outerMetas ctx' (FixityDeclaration assoc prec operators : acc) rest
    go outerMetas ctx acc (SingleStatement s : rest) =
        go outerMetas ctx (s : acc) rest
    go outerMetas ctx acc (DataGroup _ : rest) =
        go outerMetas ctx acc rest

checkDefGroupInWhere ::
    ElabOps ->
    Set Int ->
    Context ->
    [DefinitionItem] ->
    Elab (Context, [(Bool, Identifier, Expression, Expression)])
checkDefGroupInWhere ops outerMetas context items = do
    (ctxWithDefs, checkedDefs) <- checkMutualCore ops False outerMetas context items
    pure (ctxWithDefs, checkedDefs)

{- | checks a top-level mutual group after claiming every member name.
the group shares one recursive context, and replacement fails before elaboration.
-}
checkMutualDefinitionsElab ::
    ElabOps ->
    Context ->
    [DefinitionItem] ->
    Elab (Context, [(Bool, Identifier, Expression, Expression)])
checkMutualDefinitionsElab ops context items = do
    let names = [name | (_, name, _, _) <- items]
    _ <- liftEither (either (Left . diagError) Right (claimGlobalNames names context))
    resolvedItems <- liftEither (resolveMutualItems items)
    checkMutualCore ops True Set.empty context resolvedItems

{- | resolves source binders in a mutual definition group.
all members share one allocator so signatures and bodies retain matching ids.
-}
resolveMutualItems :: [DefinitionItem] -> Either TypeError [DefinitionItem]
resolveMutualItems items =
    case traverse statementDefinitionItem (resolveStatements (map definitionItemStatement items)) of
        Just resolvedItems -> Right resolvedItems
        Nothing -> Left (CannotSynthesizeType (Variable fallbackName))
  where
    fallbackName = case items of
        (_, name, _, _) : _ -> name
        [] -> Identifier "_"

{- | converts each definition item to syntax for the shared source resolver.
function clauses and plain definitions keep their distinct declaration forms.
-}
definitionItemStatement :: DefinitionItem -> Statement
definitionItemStatement (partial, name, maybeType, Left body) =
    Definition partial name maybeType body
definitionItemStatement (partial, name, maybeType, Right clauses) =
    FunctionDefinition partial name maybeType clauses

{- | restores definition items after source resolution.
unexpected statement forms fail explicitly rather than dropping a group member.
-}
statementDefinitionItem :: Statement -> Maybe DefinitionItem
statementDefinitionItem (Definition partial name maybeType body) =
    Just (partial, name, maybeType, Left body)
statementDefinitionItem (FunctionDefinition partial name maybeType clauses) =
    Just (partial, name, maybeType, Right clauses)
statementDefinitionItem _ = Nothing

checkMutualCore ::
    ElabOps ->
    Bool ->
    Set Int ->
    Context ->
    [DefinitionItem] ->
    Elab (Context, [(Bool, Identifier, Expression, Expression)])
checkMutualCore ops isTopLevel excludedMetas context items = do
    -- validates the arity of all function definitions.
    forM_ items $ \(_, name, _, bodyOrClauses) -> case bodyOrClauses of
        Right [] -> throwError (CannotSynthesizeType (Variable name))
        Right (firstClause : restClauses) ->
            case List.find ((/= length (clausePats firstClause)) . length . clausePats) restClauses of
                Just badClause ->
                    throwError (ArityMismatch name (length (clausePats firstClause)) (length (clausePats badClause)))
                Nothing -> pure ()
        Left _ -> pure ()

    checkNoDependentMutualPartial
        [(isPartial, name, declTy) | (isPartial, name, Just declTy, _) <- items]

    -- prepares each definition's expected type and source body.
    prepared <- traverse prepareItem items
    let cliqueNames = Set.fromList [name | (_, name, _, _, _) <- prepared]
        sharedRecursiveContext =
            ( foldr
                (\(_, name, _, prepType, _) ctx -> extendContextType name prepType ctx)
                context
                prepared
            )
                { contextActiveDefinitions = Set.union cliqueNames (contextActiveDefinitions context)
                }

    -- elaborates all bodies in the shared recursive context.
    elaborated <- traverse (elaborateItem sharedRecursiveContext) prepared

    let anyUnannotated = any (\(_, _, mDecl, _, _) -> Maybe.isNothing mDecl) prepared
    if isTopLevel
        then
            if anyUnannotated
                then finishElaborationWith ops
                else finishElaborationStrictWith ops
        else solvePendingInstances

    -- zonks the resulting types and bodies.
    zonked <-
        traverse
            ( \(isPartial, name, mDecl, prepType, elabBody) -> do
                zType <- zonk prepType
                zBody <- zonk elabBody
                pure (isPartial, name, mDecl, zType, zBody)
            )
            elaborated

    -- checks termination for the complete recursive group.
    case zonked of
        [(isPartial, name, _, zType, zBody)] ->
            unless isPartial (checkTerminationElab context name zType zBody)
        _ ->
            checkMutualTerminationElab
                context
                [(isPartial, name, zType, zBody) | (isPartial, name, _, zType, zBody) <- zonked]

    -- zonks types again after termination checking.
    reZonked <-
        traverse
            ( \(isPartial, name, mDecl, zType, zBody) -> do
                zType' <- zonk zType
                zBody' <- zonk zBody
                pure (isPartial, name, mDecl, zType', zBody')
            )
            zonked

    checkNoDependentMutualPartial
        [(isP, name, zType') | (isP, name, _, zType', _) <- reZonked]

    forM_ reZonked $ \(isPartial, name, mDecl, zType', _) ->
        when (isPartial && Maybe.isNothing mDecl) $
            void (checkPartialWitness ops context name zType')

    finalDefs <- generalizeGroup isTopLevel excludedMetas context reZonked
    resolvedDefs <-
        if isTopLevel
            then do
                solveUnivConstraints
                traverse (\(isP, name, ty, body) -> (,,,) isP name <$> zonk ty <*> zonk body) finalDefs
            else pure finalDefs

    checkNoDependentMutualPartial
        [(isP, name, finalType) | (isP, name, finalType, _) <- resolvedDefs]

    witnesses <-
        if isTopLevel
            then
                concat
                    <$> traverse
                        ( \(isPartial, name, finalType, _) ->
                            if isPartial
                                then do
                                    witness <- settledPartialWitness ops context name finalType
                                    pure [(name, witness)]
                                else pure []
                        )
                        resolvedDefs
            else
                concat
                    <$> traverse
                        ( \(isPartial, name, finalType, _) ->
                            if isPartial
                                then do
                                    w <- checkPartialWitness ops context name finalType
                                    zw <- zonk w
                                    pure [(name, zw)]
                                else pure []
                        )
                        resolvedDefs

    zonkedFacts <-
        if isTopLevel
            then do
                rawFacts <- gets elabRunFacts
                traverse (\(factName, factExpr, steps) -> (,,) factName <$> zonk factExpr <*> pure steps) rawFacts
            else pure []

    let baseUpdatedContext = case resolvedDefs of
            [(isPartial, name, finalType, finalBody)] ->
                if isPartial
                    then extendContextPartialDefinition name finalType finalBody context
                    else extendContextDefinition name finalType finalBody context
            _ -> extendContextMutualDefinitions resolvedDefs context
        updatedContext = mergeRunFacts zonkedFacts (foldr (\(name, witness) ctx -> recordPartialWitness name witness ctx) baseUpdatedContext witnesses)
        finalContext =
            if isTopLevel
                then updatedContext
                else updatedContext{contextLocals = [name | (_, name, _, _) <- resolvedDefs] ++ contextLocals updatedContext}
    pure (finalContext, resolvedDefs)
  where
    checkNoDependentMutualPartial defs =
        let partialNames = [name | (True, name, _) <- defs]
         in when (length defs > 1 && not (null partialNames)) $
                forM_ defs $ \(_, memberName, memberType) ->
                    let typeVars = freeVariables memberType
                     in forM_ (filter (`Set.member` typeVars) partialNames) $ \partialName ->
                            throwError (DependentMutualPartial memberName partialName)

    prepareItem (isPartial, name, mDecl, bodyOrClauses) =
        localTrace ("while preparing definition '" <> prettyIdentifier name <> "'") $ do
            elabDecl <- traverse ((if isTopLevel then elaborateSignatureWith else elaborateDeclaredTypeWith) ops context) mDecl
            prepType <- case elabDecl of
                Just ty -> pure ty
                Nothing -> do
                    inferredUniverse <- freshUnivVar
                    freshMeta context (Universe (UVar inferredUniverse))
            pure (isPartial, name, mDecl, prepType, bodyOrClauses)

    elaborateItem recCtx (isPartial, name, mDecl, prepType, bodyOrClauses) =
        localTrace ("while checking definition '" <> prettyIdentifier name <> "'") $ do
            elabBody <- case (mDecl, bodyOrClauses) of
                (Just _, Right clauses) -> do
                    runFactsBefore <- gets elabRunFacts
                    normalized <- normalizeClausePatterns (opSynthesize ops) recCtx prepType clauses
                    modify (\state -> state{elabRunFacts = runFactsBefore})
                    let normalizedBody = compileClauses (definedAsTrue context) (Just prepType) normalized
                    opCheck ops recCtx (nameSignatureParameters recCtx prepType normalizedBody) prepType
                (Just _, Left bodyExpr) -> opCheck ops recCtx (nameSignatureParameters recCtx prepType bodyExpr) prepType
                (Nothing, Right clauses)
                    | not (hasNumericClausePatterns clauses) -> do
                        let rawBody = compileClauses (definedAsTrue context) Nothing clauses
                        (elaboratedBody, rawType) <- opSynthesize ops recCtx rawBody
                        unify recCtx prepType rawType
                        pure elaboratedBody
                (Nothing, Right clauses) -> do
                    functionType <- inferClauseType recCtx clauses
                    unify recCtx prepType functionType
                    runFactsBefore <- gets elabRunFacts
                    normalized <- normalizeClausePatterns (opSynthesize ops) recCtx functionType clauses
                    modify (\state -> state{elabRunFacts = runFactsBefore})
                    zonkedFunctionType <- zonk functionType
                    let normalizedBody = compileClauses (definedAsTrue context) (Just zonkedFunctionType) normalized
                    opCheck ops recCtx (nameSignatureParameters recCtx zonkedFunctionType normalizedBody) zonkedFunctionType
                (Nothing, Left bodyExpr) -> do
                    (elaboratedBody, rawType) <- opSynthesize ops recCtx bodyExpr
                    unify recCtx prepType rawType
                    pure elaboratedBody
            pure (isPartial, name, mDecl, prepType, elabBody)

{- | the witness of a partial definition whose type is settled, checked like the definition itself.
the witness is made after the levels of the type were given out, so its own solutions and levels are
checked here, and it must not ask for another level in the type.
-}
settledPartialWitness :: ElabOps -> Context -> Identifier -> Expression -> Elab Expression
settledPartialWitness ops context name definitionType = do
    levels <- gets univSubst
    witness <- checkPartialWitness ops context name definitionType
    finishElaborationStrictWith ops
    solveUnivConstraints
    settled <- gets univSubst
    unless (Map.intersection settled levels == levels) $
        throwError (UniverseInconsistency "the witness of a partial definition needs another level in its type")
    zonk witness

-- | the term that shows that the type of a partial definition has a member: a parameter or the default of an instance.
checkPartialWitness :: ElabOps -> Context -> Identifier -> Expression -> Elab Expression
checkPartialWitness ops baseContext name defType = do
    (telescopeBinders, witnessCtx, codomain) <- peelBinders baseContext [] defType
    witnessBody <- case List.find (\(_, dom) -> definitionallyEqual witnessCtx dom codomain) (reverse [(p', dom) | (_, p', dom) <- telescopeBinders]) of
        Just (p', _) -> pure (Variable p')
        Nothing -> do
            let hasInhabited =
                    Map.member (Identifier "Inhabited") (contextRecords witnessCtx)
                        && Map.member (Identifier "default") (contextTypes witnessCtx)
            if not hasInhabited
                then throwError (MissingPartialWitness name codomain)
                else do
                    let inhabitedGoal = Application Explicit (Variable (Identifier "Inhabited")) codomain
                    ready <- instanceReady witnessCtx inhabitedGoal
                    if not ready
                        then do
                            dictMeta <- resolveOrDeferInstance witnessCtx inhabitedGoal
                            pure (Application Instance (Application Implicit (Variable (Identifier "default")) codomain) dictMeta)
                        else do
                            mDict <- catchElab (Just <$> resolveOrDeferInstance witnessCtx inhabitedGoal) (const (pure Nothing))
                            case mDict of
                                Just dictExpr ->
                                    pure (Application Instance (Application Implicit (Variable (Identifier "default")) codomain) dictExpr)
                                Nothing ->
                                    throwError (MissingPartialWitness name codomain)
    let rawWitness = foldr (\(vis, p', dom) acc -> Lambda vis p' (Just dom) acc) witnessBody telescopeBinders
    catchElab
        (opCheck ops baseContext rawWitness defType)
        (\_ -> throwError (MissingPartialWitness name codomain))
  where
    peelBinders ctx binders expr = do
        z <- zonk expr
        case weakHeadNormalType ctx z of
            Pi vis p dom codom -> do
                p' <- freshLocal (if p == Identifier "_" then Identifier "x" else p)
                let codom' = substitute p (Variable p') codom
                    ctx' = extendContextType p' dom ctx
                peelBinders ctx' ((vis, p', dom) : binders) codom'
            codomain -> pure (reverse binders, ctx, codomain)

generalizeGroup ::
    Bool ->
    Set Int ->
    Context ->
    [(Bool, Identifier, Maybe Expression, Expression, Expression)] ->
    Elab [(Bool, Identifier, Expression, Expression)]
generalizeGroup isTopLevel excludedMetas context defs = do
    registry <- gets metaRegistry
    substitutions <- gets metaSubst
    pending <- gets pendingInstances
    outerZonkedMetas <-
        if Set.null excludedMetas
            then pure Set.empty
            else Set.fromList . concat <$> traverse (fmap orderedMetaIds . zonk . MetaVar) (Set.toList excludedMetas)
    let isGeneralizable mId =
            Map.notMember mId substitutions
                && Set.notMember mId outerZonkedMetas
                && case Map.lookup mId registry of
                    Just info -> not (metaIsUserHole info)
                    Nothing -> False
        collectMeta mId (visited, acc)
            | Set.member mId visited || not (isGeneralizable mId) = pure (visited, acc)
            | otherwise = do
                let visited1 = Set.insert mId visited
                deps <- case Map.lookup mId registry of
                    Just info -> orderedMetaIds <$> zonk (metaInfoExpected info)
                    Nothing -> pure []
                (visited2, acc2) <- foldM (flip collectMeta) (visited1, acc) deps
                pure (visited2, acc2 ++ [mId])
    candsPerDef <-
        traverse
            ( \(_, _, mDecl, zType, _) ->
                if Maybe.isJust mDecl
                    then pure []
                    else snd <$> foldM (flip collectMeta) (Set.empty, []) (orderedMetaIds zType)
            )
            defs
    let allCands = List.nub (concat candsPerDef)
        allCandSet = Set.fromList allCands
    zonkedPending <- traverse (\(meta, savedCtx, constraint) -> (,,) <$> zonk meta <*> pure savedCtx <*> zonk constraint) pending
    let partitionPending (zMeta, savedCtx, zConstraint) =
            let cMetas = Set.fromList (orderedMetaIds zConstraint)
             in if not (Set.null cMetas) && Set.isSubsetOf cMetas allCandSet
                    then Right (zMeta, zConstraint)
                    else Left (zMeta, savedCtx, zConstraint)
        (nonLocalPending, localPending) =
            foldr
                ( \p (bad, good) -> case partitionPending p of
                    Left x -> (x : bad, good)
                    Right x -> (bad, x : good)
                )
                ([], [])
                zonkedPending
    when (isTopLevel && not (null nonLocalPending)) $
        case nonLocalPending of
            (_, _, badConstraint) : _ -> throwError (NoInstanceFound badConstraint)
            [] -> pure ()
    if isTopLevel
        then modify (\s -> s{pendingInstances = []})
        else modify (\s -> s{pendingInstances = nonLocalPending})
    if null allCands && null localPending
        then pure [(isPartial, name, zType, zBody) | (isPartial, name, _, zType, zBody) <- defs]
        else do
            let allUsed =
                    Set.unions $
                        Set.fromList (Map.keys (contextTypes context))
                            : [allIdentifiers zType | (_, _, _, zType, _) <- defs]
                            ++ [allIdentifiers zBody | (_, _, _, _, zBody) <- defs]
                            ++ [allIdentifiers c | (_, c) <- localPending]
                typeNames = freshGeneralizedNames allUsed allCands
                usedAfterTypes = Set.union allUsed (Set.fromList typeNames)
                typeReplacements = Map.fromList (zip allCands typeNames)
                (uniqueConstraints, dictReplacements, _) =
                    foldl addConstraint ([], Map.empty, usedAfterTypes) localPending
                  where
                    addConstraint (acc, dictMap, usedSet) (zMeta, zConstraint) =
                        case List.find (\(_, existing) -> alphaEquivalent existing zConstraint) acc of
                            Just (existingDict, _) ->
                                let dictMap' = case zMeta of
                                        MetaVar dId -> Map.insert dId existingDict dictMap
                                        _ -> dictMap
                                 in (acc, dictMap', usedSet)
                            Nothing ->
                                let dictName = freshLocalIdentifier (Identifier "_dict") usedSet
                                    dictMap' = case zMeta of
                                        MetaVar dId -> Map.insert dId dictName dictMap
                                        _ -> dictMap
                                 in (acc ++ [(dictName, zConstraint)], dictMap', Set.insert dictName usedSet)
                wrappersMap =
                    Map.fromList
                        [ (name, (cands, insts))
                        | ((_, name, mDecl, _, _), cands) <- zip defs candsPerDef
                        , Maybe.isNothing mDecl
                        , let candSet = Set.fromList cands
                              insts =
                                [ (dictName, zConstraint, cMetas)
                                | (dictName, zConstraint) <- uniqueConstraints
                                , let cMetas = Set.fromList (orderedMetaIds zConstraint)
                                , Set.isSubsetOf cMetas candSet
                                ]
                        ]
            traverse
                ( \((isPartial, name, mDecl, zType, zBody), cands) ->
                    case mDecl of
                        Just _ ->
                            let rewrittenBody = rewriteSiblingCalls wrappersMap typeReplacements Set.empty Set.empty zBody
                             in pure (isPartial, name, zType, rewrittenBody)
                        Nothing -> do
                            let candSet = Set.fromList cands
                                insts =
                                    [ (dictName, zConstraint)
                                    | (dictName, zConstraint) <- uniqueConstraints
                                    , Set.isSubsetOf (Set.fromList (orderedMetaIds zConstraint)) candSet
                                    ]
                                dictSet = Set.fromList (map fst insts)
                                localTypeRepl = Map.filterWithKey (\k _ -> Set.member k candSet) typeReplacements
                                localDictRepl = Map.filter (`Set.member` dictSet) dictReplacements
                                replacements = Map.union localTypeRepl localDictRepl
                                rewrittenBody = rewriteSiblingCalls wrappersMap typeReplacements candSet dictSet zBody
                                genType = replaceMetas replacements zType
                                genBody = replaceMetas replacements rewrittenBody
                            candKinds <-
                                traverse
                                    ( \mId -> case Map.lookup mId registry of
                                        Just info -> replaceMetas replacements <$> (zonk (metaInfoExpected info) >>= generalizedKind)
                                        Nothing -> pure (Universe TypeLevel)
                                    )
                                    cands
                            let (constrainedType, constrainedBody) =
                                    foldr
                                        ( \(dictName, rawConstraint) (ty, term) ->
                                            let constraint = replaceMetas replacements rawConstraint
                                             in ( Pi Instance dictName constraint ty
                                                , Lambda Instance dictName (Just constraint) term
                                                )
                                        )
                                        (genType, genBody)
                                        insts
                                (finalType, finalBody) =
                                    foldr
                                        ( \(tName, kind) (ty, term) ->
                                            ( Pi Implicit tName kind ty
                                            , Lambda Implicit tName (Just kind) term
                                            )
                                        )
                                        (constrainedType, constrainedBody)
                                        (zip [generalizedName typeReplacements mId | mId <- cands] candKinds)
                            pure (isPartial, name, finalType, finalBody)
                )
                (zip defs candsPerDef)

rewriteSiblingCalls ::
    Map.Map Identifier ([Int], [(Identifier, Expression, Set Int)]) ->
    Map.Map Int Identifier ->
    Set Int ->
    Set Identifier ->
    Expression ->
    Expression
rewriteSiblingCalls wrappersMap typeReplacements callerCands callerDicts = go Set.empty
  where
    go shadowed expr = case expr of
        Variable ident
            | Set.notMember ident shadowed
            , Just (cands, insts) <- Map.lookup ident wrappersMap ->
                let withImplicits =
                        foldl
                            ( \fn mId ->
                                let arg =
                                        if Set.member mId callerCands
                                            then Variable (generalizedName typeReplacements mId)
                                            else MetaVar mId
                                 in Application Implicit fn arg
                            )
                            (Variable ident)
                            cands
                    withInstances =
                        foldl
                            ( \fn (dictName, _, _) ->
                                if Set.member dictName callerDicts
                                    then Application Instance fn (Variable dictName)
                                    else fn
                            )
                            withImplicits
                            insts
                 in withInstances
        Application vis f a -> Application vis (go shadowed f) (go shadowed a)
        Lambda vis p mTy body ->
            Lambda vis p (fmap (go shadowed) mTy) (go (Set.insert p shadowed) body)
        Pi vis p dom cod ->
            Pi vis p (go shadowed dom) (go (Set.insert p shadowed) cod)
        Let p mTy def body ->
            Let p (fmap (go shadowed) mTy) (go shadowed def) (go (Set.insert p shadowed) body)
        Case target motive branches ->
            Case
                (go shadowed target)
                (fmap (\(mv, mt) -> (mv, go (Set.insert mv shadowed) mt)) motive)
                (map goBranch branches)
          where
            goBranch (CaseBranch pat rhss wheres) =
                let shadowed' = foldr Set.insert shadowed (patternBindings pat ++ concatMap statementBindings wheres)
                    goGuard (BoolGuard g) = BoolGuard (go shadowed' g)
                    goGuard (PatGuard p g) = PatGuard p (go shadowed' g)
                    goRhs (GuardedRhs gs b) = GuardedRhs (map goGuard gs) (go shadowed' b)
                 in CaseBranch pat (map goRhs rhss) wheres
        Annotation t ty -> Annotation (go shadowed t) (go shadowed ty)
        ByRun inner -> ByRun (go shadowed inner)
        Located sp inner -> Located sp (go shadowed inner)
        Projection t fld -> Projection (go shadowed t) fld
        RecordLiteral r flds -> RecordLiteral r [(f, go shadowed v) | (f, v) <- flds]
        Tuple elems -> Tuple (map (go shadowed) elems)
        other -> other

{- | allocates stable local binders for generalized metavariables.
display names avoid all names already in scope and identities advance past the used high-water mark.
-}
freshGeneralizedNames :: Set Identifier -> [Int] -> [Identifier]
freshGeneralizedNames used metaIds = choose used (Set.map unIdentifier used) metaIds 0
  where
    {- \| selects one unreserved display name and allocates its local identity.
    each allocation becomes unavailable to later generalized binders.
    -}
    choose _ _ [] _ = []
    choose usedIdentities usedDisplays identifiersWithHead@(_ : remaining) index =
        let displayName = nameAt index
         in if Set.member displayName usedDisplays
                then choose usedIdentities usedDisplays identifiersWithHead (index + 1)
                else
                    let localName = freshLocalIdentifier (Identifier displayName) usedIdentities
                     in localName : choose (Set.insert localName usedIdentities) (Set.insert displayName usedDisplays) remaining (index + 1)

    {- \| maps an index to a readable generalized type-variable spelling.
    single letters are preferred before numeric suffixes are introduced.
    -}
    nameAt index
        | index < 26 = Text.singleton (toEnum (fromEnum 'a' + index))
        | otherwise = "a" <> Text.pack (show index)

{- | looks up the generated binder associated with a generalized meta.
missing mappings indicate an internal inconsistency and fail with the meta id.
-}
generalizedName :: Map.Map Int Identifier -> Int -> Identifier
generalizedName names metaId =
    case Map.lookup metaId names of
        Just name -> name
        Nothing -> error ("missing generalized binder for meta " ++ show metaId)

allIdentifiers :: Expression -> Set Identifier
allIdentifiers expr = case expr of
    Variable ident -> Set.singleton ident
    Application _ f a -> Set.union (allIdentifiers f) (allIdentifiers a)
    Lambda _ p mTy term -> Set.insert p (Set.union (maybe Set.empty allIdentifiers mTy) (allIdentifiers term))
    Pi _ p dom cod -> Set.insert p (Set.union (allIdentifiers dom) (allIdentifiers cod))
    Let p mTy def term -> Set.insert p (Set.unions [maybe Set.empty allIdentifiers mTy, allIdentifiers def, allIdentifiers term])
    Case target motive branches ->
        Set.unions
            ( allIdentifiers target
                : maybe Set.empty (\(mv, mt) -> Set.insert mv (allIdentifiers mt)) motive
                : map branchIdents branches
            )
      where
        branchIdents (CaseBranch _ rhss _) = Set.unions (map rhsIdents rhss)
        rhsIdents (GuardedRhs guards b) = Set.unions (allIdentifiers b : map guardIdents guards)
        guardIdents (BoolGuard e) = allIdentifiers e
        guardIdents (PatGuard _ e) = allIdentifiers e
    Annotation term ty -> Set.union (allIdentifiers term) (allIdentifiers ty)
    ByRun inner -> allIdentifiers inner
    Located _ inner -> allIdentifiers inner
    Projection term _ -> allIdentifiers term
    RecordLiteral _ fields -> Set.unions (map (allIdentifiers . snd) fields)
    Tuple elements -> Set.unions (map allIdentifiers elements)
    _ -> Set.empty

replaceMetas :: Map.Map Int Identifier -> Expression -> Expression
replaceMetas replacements expression = case expression of
    MetaVar mId -> maybe expression Variable (Map.lookup mId replacements)
    Application visibility f a -> Application visibility (replaceMetas replacements f) (replaceMetas replacements a)
    Lambda visibility parameter maybeType bdy -> Lambda visibility parameter (replaceMetas replacements <$> maybeType) (replaceMetas replacements bdy)
    Pi visibility parameter domain codomain -> Pi visibility parameter (replaceMetas replacements domain) (replaceMetas replacements codomain)
    Let parameter maybeType definition bdy -> Let parameter (replaceMetas replacements <$> maybeType) (replaceMetas replacements definition) (replaceMetas replacements bdy)
    Case target motive branches -> Case (replaceMetas replacements target) ((\(name, ty) -> (name, replaceMetas replacements ty)) <$> motive) (map replaceBranch branches)
      where
        replaceBranch branch = branch{branchRhss = map replaceRhs (branchRhss branch)}
        replaceRhs rhs =
            rhs
                { guardedRhsGuards = map replaceGuard (guardedRhsGuards rhs)
                , guardedRhsBody = replaceMetas replacements (guardedRhsBody rhs)
                }
        replaceGuard (BoolGuard g) = BoolGuard (replaceMetas replacements g)
        replaceGuard (PatGuard pat g) = PatGuard pat (replaceMetas replacements g)
    Annotation term ty -> Annotation (replaceMetas replacements term) (replaceMetas replacements ty)
    ByRun inner -> ByRun (replaceMetas replacements inner)
    Located spanInfo inner -> Located spanInfo (replaceMetas replacements inner)
    Projection term field -> Projection (replaceMetas replacements term) field
    RecordLiteral recName fields -> RecordLiteral recName [(name, replaceMetas replacements value) | (name, value) <- fields]
    Tuple elements -> Tuple (map (replaceMetas replacements) elements)
    other -> other

elaborateDeclaredTypeWith :: ElabOps -> Context -> Expression -> Elab Expression
elaborateDeclaredTypeWith ops context sourceType = do
    (declaredType, wrappedPairs, _) <-
        foldM
            ( \(source, acc, ctx) spelling -> do
                ident <- freshLocal spelling
                level <- freshUnivVar
                kMeta <- freshMeta ctx (Universe (UVar level))
                pure (substitute spelling (Variable ident) source, acc ++ [(ident, kMeta)], extendContextType ident kMeta ctx)
            )
            (sourceType, [], context)
            (freeTypeVariables context sourceType)
    let kindMetas = map snd wrappedPairs
        wrapped =
            foldr
                (\(ident, kMeta) body -> Pi Implicit ident kMeta body)
                declaredType
                wrappedPairs
    (elabType, typeUniverse) <- opCheckIsType ops context wrapped
    _ <- extractUniverseLevel context typeUniverse
    forM_ kindMetas $ \kMeta -> case kMeta of
        MetaVar mId -> do
            subst <- gets metaSubst
            case Map.lookup mId subst of
                Nothing ->
                    solvePattern context mId [] (Universe TypeLevel)
                Just _ -> do
                    zKind <- zonk (MetaVar mId)
                    case zKind of
                        Universe level@(UVar _) -> do
                            addUnivConstraint (ULeq level TypeLevel)
                            recordSolution False mId (Universe TypeLevel)
                        _ -> pure ()
        _ -> pure ()
    zonk elabType

{- | elaborates the written type of a declaration, and refuses one that keeps a hole or an implicit argument that the type itself
does not determine, as Lean does. the body could fill it otherwise, and then the proof would choose what
the declaration states.
-}
elaborateSignatureWith :: ElabOps -> Context -> Expression -> Elab Expression
elaborateSignatureWith ops context sourceType = do
    elaborated <- elaborateDeclaredTypeWith ops context sourceType
    solvePendingInstances
    signature <- zonk elaborated
    registry <- gets metaRegistry
    case orderedMetaIds signature of
        [] -> pure signature
        metaId : _ -> do
            let info = Map.lookup metaId registry
            expected <- maybe (pure (MetaVar metaId)) (zonk . metaInfoExpected) info
            throwError (CannotSynthesizeImplicit (info >>= metaInfoName) expected)

generalizeType :: Context -> Expression -> Expression
generalizeType context signature =
    foldr
        (\ident body -> Pi Implicit ident (Universe TypeLevel) body)
        signature
        (freeTypeVariables context signature)

freeTypeVariables :: Context -> Expression -> [Identifier]
freeTypeVariables context expression =
    List.nub [ident | ident <- orderedFreeVars expression, isCandidate ident]
  where
    isCandidate ident@(Identifier name) =
        case Text.uncons name of
            Just (firstChar, _) -> isLower firstChar && Map.notMember ident (contextTypes context)
            Nothing -> False

    orderedFreeVars expr = case expr of
        Variable ident -> [ident]
        Pi _ parameter domain codomain ->
            orderedFreeVars domain ++ filter (/= parameter) (orderedFreeVars codomain)
        Application _ function argument -> orderedFreeVars function ++ orderedFreeVars argument
        Annotation term ty -> orderedFreeVars term ++ orderedFreeVars ty
        ByRun inner -> orderedFreeVars inner
        Tuple terms -> concatMap orderedFreeVars terms
        Located _ inner -> orderedFreeVars inner
        _ -> []

-- | ends an elaboration that may still generalize over instances: solves those it can and checks every solution.
finishElaborationWith :: ElabOps -> Elab ()
finishElaborationWith ops = solvePendingInstances >> checkSolutionsWith ops

-- | the same for an elaboration that leaves no instance open.
finishElaborationStrictWith :: ElabOps -> Elab ()
finishElaborationStrictWith ops = solvePendingInstances >> requireNoPendingInstances >> checkSolutionsWith ops

{- | check every solved meta against what its position expects, before the levels are solved.
a declaration that skips this step is refused when it is stored.
-}
checkSolutionsWith :: ElabOps -> Elab ()
checkSolutionsWith ops = do
    checkMetaUniversesWith ops
    checkForeignSolutionsWith ops
    modify (\s -> s{solutionsChecked = True})

{- | check the solutions that were found in another scope than that of their meta.
in a branch of a match a variable can stand for a constructor, and a term that has the type of the
meta there may not have it where the meta was made: reflexivity proves in the branch for true that the matched
value is true. the same holds for a solution that mentions a meta made in such a scope. the term is checked
against the type of its meta in the scope of the meta. a solution that is a type was read in that scope
by the comparison of the sorts, which knows where a proposition may stand for a type.
-}
checkForeignSolutionsWith :: ElabOps -> Elab ()
checkForeignSolutionsWith ops = do
    solutions <- gets metaSubst
    registry <- gets metaRegistry
    foreignIds <- gets foreignSolutions
    let origin metaId = metaInfoContext <$> Map.lookup metaId registry
        mentionsForeign info solution = or [readsDifferently inner (metaInfoContext info) | Just inner <- map origin (orderedMetaIds solution)]
    forM_ (Map.toList solutions) $ \(metaId, solution) ->
        forM_ (Map.lookup metaId registry) $ \info ->
            when (Set.member metaId foreignIds || mentionsForeign info solution) $ do
                saved <- get
                modify (\s -> s{activeSpan = metaInfoSpan info, elabTrace = metaInfoTrace info})
                expected <- zonk (metaInfoExpected info)
                settled <- zonk solution
                case weakHeadNormalType (metaInfoContext info) expected of
                    Universe _ -> pure ()
                    _ -> void (opCheck ops (metaInfoContext info) settled expected)
                after <- get
                put saved{nextUnivVar = nextUnivVar after, univConstraints = univConstraints after}

{- | check that every solved meta lives in the sort its position expects.
a solution whose sort cannot be compared with the sort a declared argument
asks for, such as a proposition where a type is wanted, is a mismatch. metas
the elaborator invents for unannotated binders and results are not declared,
because they may legitimately stand for proofs. comparable sorts relate
through level constraints or a direct numeric check.
-}
checkMetaUniversesWith :: ElabOps -> Elab ()
checkMetaUniversesWith ops = do
    solutions <- gets metaSubst
    registry <- gets metaRegistry
    forM_ (Map.toList solutions) $ \(metaId, solution) ->
        forM_ (Map.lookup metaId registry) $ \info -> do
            let context = metaInfoContext info
            expected <- zonk (metaInfoExpected info)
            case weakHeadNormalType context expected of
                Universe expectedLevel -> do
                    zonkedSolution <- zonk solution
                    actual <- solutionUniverse context zonkedSolution
                    case actual of
                        Nothing ->
                            throwError
                                ( UniverseInconsistency
                                    ( "cannot determine universe level of inferred type '"
                                        <> prettyExpression zonkedSolution
                                        <> "'"
                                    )
                                )
                        Just actualLevel
                            | isPropLevel actualLevel /= isPropLevel expectedLevel ->
                                when (metaIsDeclared info) (throwError (TypeMismatch (Universe expectedLevel) (Universe actualLevel)))
                            | hasUniverseVariable actualLevel || hasUniverseVariable expectedLevel -> do
                                addUnivConstraint (ULeq actualLevel expectedLevel)
                                addUnivConstraint (ULeq expectedLevel actualLevel)
                            | actualLevel == expectedLevel -> pure ()
                            | universeLevelToInt actualLevel > universeLevelToInt expectedLevel ->
                                throwError
                                    ( UniverseInconsistency
                                        ( "inferred type '"
                                            <> prettyExpression zonkedSolution
                                            <> "' lives in a larger universe than the one it is used at"
                                        )
                                    )
                            | otherwise ->
                                throwError (TypeMismatch (Universe expectedLevel) (Universe actualLevel))
                _ -> pure ()
  where
    hasUniverseVariable level = case level of
        UFixed _ -> False
        UVar _ -> True
        UMax left right -> hasUniverseVariable left || hasUniverseVariable right
        USucc inner -> hasUniverseVariable inner

    solutionUniverse context solution = do
        saved <- get
        result <-
            catchElab
                ( do
                    (_, solutionType) <- opCheckIsType ops context solution
                    zonkedType <- zonk solutionType
                    after <- get
                    let mLevel = case weakHeadNormalType context zonkedType of
                            Universe level -> Just level
                            _ -> Nothing
                    pure (Just (mLevel, nextUnivVar after, univConstraints after))
                )
                (const (pure Nothing))
        put saved
        case result of
            Nothing -> pure Nothing
            Just (mLevel, newNextUniv, newConstraints) -> do
                modify (\s -> s{nextUnivVar = max (nextUnivVar s) newNextUniv, univConstraints = newConstraints})
                pure mLevel
