{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-11-16
-- modified: 2026-12-25

module TypeChecker.Meta (
    freshMetaId,
    freshMeta,
    freshNamedMeta,
    freshDeclaredMeta,
    markMetaDeclared,
    recordMeta,
    collectUnsolvedGoals,
    zonk,
    unfoldApp,
    stripLocated,
    checkPatternSpine,
    isLinear,
    pruneMetas,
    solvePattern,
    recordSolution,
    readsDifferently,
    applyCodomain,
    nameSignatureParameters,
    generalizeInference,
    generalizeRecursiveInference,
    rewriteSelfReferences,
    generalizedKind,
    orderedMetaIds,
) where

import AST (
    CaseBranch (..),
    Clause (..),
    Expression (..),
    Guard (..),
    GuardedRhs (..),
    Identifier (..),
    RecordField (..),
    Statement (..),
    UniverseLevel (..),
    Visibility (..),
    bindingKey,
 )
import Control.Monad (foldM, when)
import Control.Monad.State.Strict (gets, modify)
import qualified Data.List as List
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import qualified Data.Text as Text
import Substitution (alphaEquivalent, freeVariables, freshLocalIdentifier, patternBindings, statementBindings, substitute)
import TypeChecker.Types (
    Context (..),
    DataInfo (..),
    Elab,
    ElabState (..),
    Goal (..),
    MetaInfo (..),
    TypeError (..),
    UnivConstraint (..),
    throwError,
    weakHeadNormalType,
    orderedMetaIds,
    zonkExpr,
    zonkUnivInExpr,
 )

freshMetaId :: Elab Int
freshMetaId = do
    idx <- gets nextMetaId
    modify (\s -> s{nextMetaId = idx + 1})
    pure idx

freshMeta :: Context -> Expression -> Elab Expression
freshMeta = freshNamedMeta Nothing

freshNamedMeta :: Maybe Identifier -> Context -> Expression -> Elab Expression
freshNamedMeta mName ctx expType = do
    mId <- freshMetaId
    recordMeta False mId (mName >>= sanitizeMetaName) ctx expType
    pure (MetaVar mId)
  where
    sanitizeMetaName ident@(Identifier name)
        | ident == Identifier "_" = Nothing
        | Text.isPrefixOf "_instance" name = Nothing
        | otherwise = Just ident

{- | create a meta for an argument the signature of a callee declares at a
fixed sort. its solution must live in a comparable sort, so a proposition can
never fill a slot that asks for a type.
-}
freshDeclaredMeta :: Maybe Identifier -> Context -> Expression -> Elab Expression
freshDeclaredMeta mName ctx expType = do
    meta <- freshNamedMeta mName ctx expType
    case meta of
        MetaVar mId -> markMetaDeclared mId
        _ -> pure ()
    pure meta

-- | record that a meta stands for an argument declared at a fixed sort.
markMetaDeclared :: Int -> Elab ()
markMetaDeclared mId =
    modify (\s -> s{metaRegistry = Map.adjust (\info -> info{metaIsDeclared = True}) mId (metaRegistry s)})

{- | the kind a generalised meta is bound at. a type variable whose universe
still floats, such as the binder type of an unannotated lambda, lives in
Type.
-}
generalizedKind :: Expression -> Elab Expression
generalizedKind kind = case kind of
    Universe level@(UVar _) -> do
        modify (\state -> state{univConstraints = ULeq level TypeLevel : univConstraints state})
        pure (Universe TypeLevel)
    _ -> pure kind

generalizeInference :: Context -> Expression -> Expression -> Elab (Expression, Expression)
generalizeInference = generalizeWith Nothing

{- | like 'generalizeInference' for a definition that refers to itself: every
free self reference in the body is applied to the generalized type and
dictionary binders it is being given, so recursion stays at the same type.
-}
generalizeRecursiveInference :: Context -> Identifier -> Expression -> Expression -> Elab (Expression, Expression)
generalizeRecursiveInference context name = generalizeWith (Just name) context

generalizeWith :: Maybe Identifier -> Context -> Expression -> Expression -> Elab (Expression, Expression)
generalizeWith recursiveName context body0 expressionType0 = do
    body <- zonk body0
    expressionType <- zonk expressionType0
    registry <- gets metaRegistry
    substitutions <- gets metaSubst
    pending <- gets pendingInstances
    let isGeneralizable mId =
            Map.notMember mId substitutions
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
    (_, candidates) <- foldM (flip collectMeta) (Set.empty, []) (orderedMetaIds expressionType)
    let candidateSet = Set.fromList candidates
    zonkedPending <- traverse (\(meta, _, constraint) -> (,) <$> zonk meta <*> zonk constraint) pending
    let partitionPending (zMeta, zConstraint) =
            let cMetas = Set.fromList (orderedMetaIds zConstraint)
             in if not (Set.null cMetas) && Set.isSubsetOf cMetas candidateSet
                    then Right (zMeta, zConstraint)
                    else Left zConstraint
    generalizablePending <- case traverse partitionPending zonkedPending of
        Left badConstraint -> throwError (NoInstanceFound badConstraint)
        Right valid -> pure valid
    modify (\s -> s{pendingInstances = []})
    let allUsed =
            Set.unions
                ( Set.fromList (Map.keys (contextTypes context))
                    : allIdentifiers expressionType
                    : allIdentifiers body
                    : [allIdentifiers c | (_, c) <- generalizablePending]
                )
        typeNames = freshNames allUsed candidates
        usedAfterTypes = Set.union allUsed (Set.fromList typeNames)
        typeReplacements = Map.fromList (zip candidates typeNames)
        (uniqueConstraints, dictReplacements, _) =
            foldl addConstraint ([], Map.empty, usedAfterTypes) generalizablePending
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
        replacements = Map.union typeReplacements dictReplacements
        generalizedType = replaceMetas replacements expressionType
        generalizedBody = specializeSelf (replaceMetas replacements body)
        specializeSelf = case recursiveName of
            Nothing -> id
            Just self ->
                rewriteSelfReferences
                    self
                    ( foldl
                        (\fn (dictName, _) -> Application Instance fn (Variable dictName))
                        (foldl (\fn typeName -> Application Implicit fn (Variable typeName)) (Variable self) typeNames)
                        uniqueConstraints
                    )
    candidateKinds <-
        traverse
            ( \mId -> case Map.lookup mId registry of
                Just info -> replaceMetas replacements <$> (zonk (metaInfoExpected info) >>= generalizedKind)
                Nothing -> pure (Universe TypeLevel)
            )
            candidates
    let (constrainedType, constrainedBody) =
            foldr
                ( \(dictName, rawConstraint) (ty, term) ->
                    let constraint = replaceMetas replacements rawConstraint
                     in ( Pi Instance dictName constraint ty
                        , Lambda Instance dictName (Just constraint) term
                        )
                )
                (generalizedType, generalizedBody)
                uniqueConstraints
        (finalType, finalBody) =
            foldr
                ( \(name, kind) (ty, term) ->
                    ( Pi Implicit name kind ty
                    , Lambda Implicit name (Just kind) term
                    )
                )
                (constrainedType, constrainedBody)
                (zip typeNames candidateKinds)
    pure (finalBody, finalType)
  where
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
            branchIdents (CaseBranch _ rhss wheres) =
                Set.unions (map rhsIdents rhss ++ map stmtIdents wheres)
            rhsIdents (GuardedRhs guards b) = Set.unions (allIdentifiers b : map guardIdents guards)
            guardIdents (BoolGuard e) = allIdentifiers e
            guardIdents (PatGuard _ e) = allIdentifiers e
            stmtIdents (Definition _ name mTy defBody) =
                Set.insert name (Set.union (maybe Set.empty allIdentifiers mTy) (allIdentifiers defBody))
            stmtIdents (FunctionDefinition _ name mTy clauses) =
                Set.insert name (Set.unions (maybe Set.empty allIdentifiers mTy : map clauseIdents clauses))
            stmtIdents (FunctionClause clause) = clauseIdents clause
            stmtIdents (TypeSignature name ty) = Set.insert name (allIdentifiers ty)
            stmtIdents _ = Set.empty
            clauseIdents (Clause name _ rhss ws) =
                Set.insert name (Set.unions (map rhsIdents rhss ++ map stmtIdents ws))
        Annotation term ty -> Set.union (allIdentifiers term) (allIdentifiers ty)
        ByRun inner -> allIdentifiers inner
        Located _ inner -> allIdentifiers inner
        Projection term _ -> allIdentifiers term
        RecordLiteral _ fields -> Set.unions (map (allIdentifiers . snd) fields)
        Tuple elements -> Set.unions (map allIdentifiers elements)
        _ -> Set.empty

    freshNames used ids =
        take (length ids) [candidate | index <- [0 ..], let candidate = nameAt index, Set.notMember candidate used]
      where
        nameAt index
            | index < 26 = Identifier (Text.singleton (toEnum (fromEnum 'a' + index)))
            | otherwise = Identifier ("a" <> Text.pack (show index))

    replaceMetas replacements expression = case expression of
        MetaVar mId -> maybe expression Variable (Map.lookup mId replacements)
        Application visibility f a -> Application visibility (replaceMetas replacements f) (replaceMetas replacements a)
        Lambda visibility parameter maybeType bdy -> Lambda visibility parameter (replaceMetas replacements <$> maybeType) (replaceMetas replacements bdy)
        Pi visibility parameter domain codomain -> Pi visibility parameter (replaceMetas replacements domain) (replaceMetas replacements codomain)
        Let parameter maybeType definition bdy -> Let parameter (replaceMetas replacements <$> maybeType) (replaceMetas replacements definition) (replaceMetas replacements bdy)
        Case target motive branches -> Case (replaceMetas replacements target) ((\(name, ty) -> (name, replaceMetas replacements ty)) <$> motive) (map replaceBranch branches)
          where
            replaceBranch branch =
                branch
                    { branchRhss = map replaceRhs (branchRhss branch)
                    , branchWhere = map replaceStmt (branchWhere branch)
                    }
            replaceRhs rhs =
                rhs
                    { guardedRhsGuards = map replaceGuard (guardedRhsGuards rhs)
                    , guardedRhsBody = replaceMetas replacements (guardedRhsBody rhs)
                    }
            replaceGuard (BoolGuard g) = BoolGuard (replaceMetas replacements g)
            replaceGuard (PatGuard pat g) = PatGuard pat (replaceMetas replacements g)
            replaceStmt (Definition p n mTy e) =
                Definition p n (replaceMetas replacements <$> mTy) (replaceMetas replacements e)
            replaceStmt (FunctionDefinition p n mTy cs) =
                FunctionDefinition p n (replaceMetas replacements <$> mTy) (map replaceClause cs)
            replaceStmt (FunctionClause c) = FunctionClause (replaceClause c)
            replaceStmt (TypeSignature n ty) = TypeSignature n (replaceMetas replacements ty)
            replaceStmt otherStmt = otherStmt
            replaceClause (Clause n pats rhss ws) =
                Clause n pats (map replaceRhs rhss) (map replaceStmt ws)
        Annotation term ty -> Annotation (replaceMetas replacements term) (replaceMetas replacements ty)
        ByRun inner -> ByRun (replaceMetas replacements inner)
        Located spanInfo inner -> Located spanInfo (replaceMetas replacements inner)
        Projection term field -> Projection (replaceMetas replacements term) field
        RecordLiteral recName fields -> RecordLiteral recName [(name, replaceMetas replacements value) | (name, value) <- fields]
        Tuple elements -> Tuple (map (replaceMetas replacements) elements)
        other -> other

{- | registers a meta with the expected type, the source span and the trace
active when it was created, so an error about it can name its place.
-}
recordMeta :: Bool -> Int -> Maybe Identifier -> Context -> Expression -> Elab ()
recordMeta isUserHole mId mName context expType = do
    placeSpan <- gets activeSpan
    placeTrace <- gets elabTrace
    let info = MetaInfo mName isUserHole expType context False placeSpan placeTrace
    modify (\s -> s{metaRegistry = Map.insert mId info (metaRegistry s)})

collectUnsolvedGoals :: Elab [Goal]
collectUnsolvedGoals = do
    registry <- gets metaRegistry
    substMap <- gets metaSubst
    let unsolved = Map.filterWithKey (\mId info -> metaIsUserHole info && Map.notMember mId substMap) registry
    traverse toGoal (Map.toList unsolved)
  where
    toGoal (mId, info) = do
        zonkedExp <- zonk (metaInfoExpected info)
        let ctx = metaInfoContext info
            normExp = weakHeadNormalType ctx zonkedExp
            uniqueLocals = List.nub (contextLocals ctx)
        allLocals <- traverse (zonkLocal ctx) uniqueLocals
        let (constraintPairs, bindingPairs) = List.partition (isConstraintVar . fst) allLocals
        refinements <- concat <$> traverse (zonkRefinement ctx . fst) bindingPairs
        pure
            Goal
                { goalId = mId
                , goalName = metaInfoName info
                , goalExpected = normExp
                , goalLocals = [(bindingKey name, localType) | (name, localType) <- bindingPairs]
                , goalRefinements = [(bindingKey name, value) | (name, value) <- refinements]
                , goalConstraints = map snd constraintPairs
                }

    isConstraintVar (Identifier name) =
        Text.isPrefixOf "_instance" name || Text.isPrefixOf "_dict" name

    zonkLocal ctx ident = do
        let rawType = Map.findWithDefault (Universe TypeLevel) ident (contextTypes ctx)
        zonkedType <- zonk rawType
        let normType = weakHeadNormalType ctx zonkedType
        pure (ident, normType)

    zonkRefinement ctx ident = case Map.lookup ident (contextValues ctx) of
        Nothing -> pure []
        Just rawVal -> do
            zonkedVal <- zonk rawVal
            let normVal = weakHeadNormalType ctx zonkedVal
            pure [(ident, normVal) | not (alphaEquivalent normVal (Variable ident))]

zonk :: Expression -> Elab Expression
zonk expr = do
    substMap <- gets metaSubst
    solved <- gets univSolved
    uSubst <- gets univSubst
    let z = zonkExpr substMap expr
    pure $ if solved then zonkUnivInExpr uSubst z else z

occursIn :: Int -> Expression -> Bool
occursIn i expr = case expr of
    MetaVar j -> i == j
    Application _ f a -> occursIn i f || occursIn i a
    Lambda _ _ ty body -> maybe False (occursIn i) ty || occursIn i body
    Pi _ _ d c -> occursIn i d || occursIn i c
    Let _ ty d b -> maybe False (occursIn i) ty || occursIn i d || occursIn i b
    Case target mMotive branches ->
        occursIn i target
            || any occursInBranch branches
            || case mMotive of
                Just (_, mt) -> occursIn i mt
                Nothing -> False
      where
        occursInBranch (CaseBranch _ rhss wheres) =
            any occursInRhs rhss || any occursInStmt wheres
        occursInRhs (GuardedRhs guards body) =
            any occursInGuard guards || occursIn i body
        occursInGuard (BoolGuard g) = occursIn i g
        occursInGuard (PatGuard _ g) = occursIn i g
        occursInStmt (Definition _ _ mTy e) = maybe False (occursIn i) mTy || occursIn i e
        occursInStmt (FunctionDefinition _ _ mTy cs) = maybe False (occursIn i) mTy || any occursInClause cs
        occursInStmt (FunctionClause c) = occursInClause c
        occursInStmt (TypeSignature _ ty) = occursIn i ty
        occursInStmt _ = False
        occursInClause (Clause _ _ rhss ws) = any occursInRhs rhss || any occursInStmt ws
    Annotation t ty -> occursIn i t || occursIn i ty
    ByRun inner -> occursIn i inner
    Located _ e -> occursIn i e
    Projection term _ -> occursIn i term
    RecordLiteral _ fields -> any (occursIn i . snd) fields
    Tuple elements -> any (occursIn i) elements
    _ -> False

unfoldApp :: Expression -> (Expression, [(Visibility, Expression)])
unfoldApp expression = collect expression []
  where
    collect (Application vis fn arg) args = collect (stripLocated fn) ((vis, arg) : args)
    collect headExpr args = (stripLocated headExpr, args)

stripLocated :: Expression -> Expression
stripLocated (Located _ e) = stripLocated e
stripLocated e = e

checkPatternSpine :: Map.Map Int MetaInfo -> Context -> Int -> [(Visibility, Expression)] -> Maybe [(Visibility, Identifier)]
checkPatternSpine reg ctx mId = traverse extractVar
  where
    allowedVars = case Map.lookup mId reg of
        Just info -> Map.keysSet (contextTypes (metaInfoContext info))
        Nothing -> Map.keysSet (contextTypes ctx)
    constructorNames =
        Set.fromList
            [ cName
            | info <- Map.elems (contextData ctx)
            , (cName, _) <- dataConstructors info
            ]
    isBoundLocal ident =
        Set.notMember ident allowedVars
            && Map.member ident (contextTypes ctx)
            && Map.notMember ident (contextData ctx)
            && Map.notMember ident (contextValues ctx)
            && Set.notMember ident constructorNames
    extractVar (vis, expr) = case stripLocated expr of
        Variable ident | isBoundLocal ident -> Just (vis, ident)
        _ -> Nothing

isLinear :: [(Visibility, Identifier)] -> Bool
isLinear vars =
    let idents = map snd vars
     in Set.size (Set.fromList idents) == length idents

pruneMetas :: Int -> Set.Set Identifier -> Expression -> Elab Expression
pruneMetas rootMetaId validVars expr = case expr of
    MetaVar k -> do
        substMap <- gets metaSubst
        case Map.lookup k substMap of
            Just solved -> pruneMetas rootMetaId validVars solved
            Nothing -> do
                reg <- gets metaRegistry
                case Map.lookup k reg of
                    Just info ->
                        let kCtx = metaInfoContext info
                            varsK = Map.keysSet (contextTypes kCtx)
                            extraVars = Set.difference varsK validVars
                         in if Set.null extraVars
                                then pure (MetaVar k)
                                else do
                                    zExp <- zonk (metaInfoExpected info)
                                    prunedExp <- pruneMetas rootMetaId validVars zExp
                                    zPrunedExp <- zonk prunedExp
                                    case Set.lookupMin (Set.difference (freeVariables zPrunedExp) validVars) of
                                        Just escaped -> throwError (ScopeEscapeFailed rootMetaId escaped expr)
                                        Nothing -> do
                                            let prunedCtx =
                                                    kCtx
                                                        { contextTypes = Map.filterWithKey (\v _ -> Set.member v validVars) (contextTypes kCtx)
                                                        , contextLocals = filter (`Set.member` validVars) (contextLocals kCtx)
                                                        }
                                            k'Id <- freshMetaId
                                            recordMeta (metaIsUserHole info) k'Id (metaInfoName info) prunedCtx zPrunedExp
                                            when (metaIsDeclared info) (markMetaDeclared k'Id)
                                            let k'Expr = MetaVar k'Id
                                            recordSolution False k k'Expr
                                            pure k'Expr
                    Nothing -> pure (MetaVar k)
    Application vis f a -> Application vis <$> pruneMetas rootMetaId validVars f <*> pruneMetas rootMetaId validVars a
    Lambda vis p mTy body ->
        Lambda vis p
            <$> traverse (pruneMetas rootMetaId validVars) mTy
            <*> pruneMetas rootMetaId (Set.insert p validVars) body
    Pi vis p dom cod ->
        Pi vis p
            <$> pruneMetas rootMetaId validVars dom
            <*> pruneMetas rootMetaId (Set.insert p validVars) cod
    Let p mTy def body ->
        Let p
            <$> traverse (pruneMetas rootMetaId validVars) mTy
            <*> pruneMetas rootMetaId validVars def
            <*> pruneMetas rootMetaId (Set.insert p validVars) body
    Case target mMotive branches ->
        Case
            <$> pruneMetas rootMetaId validVars target
            <*> traverse (\(mv, mt) -> (,) mv <$> pruneMetas rootMetaId (Set.insert mv validVars) mt) mMotive
            <*> traverse pruneBranch branches
      where
        pruneBranch (CaseBranch pat rhss wheres) = do
            let branchVars =
                    Set.union
                        validVars
                        (Set.fromList (patternBindings pat ++ concatMap statementBindings wheres))
            rhss' <- traverse (pruneRhs branchVars) rhss
            wheres' <- traverse (pruneStmt branchVars) wheres
            pure (CaseBranch pat rhss' wheres')
        pruneRhs vars (GuardedRhs guards body) = do
            (guards', bodyVars) <- foldM pruneGuard ([], vars) guards
            body' <- pruneMetas rootMetaId bodyVars body
            pure (GuardedRhs guards' body')
        pruneGuard (acc, vars) (BoolGuard g) = do
            g' <- pruneMetas rootMetaId vars g
            pure (acc ++ [BoolGuard g'], vars)
        pruneGuard (acc, vars) (PatGuard pat g) = do
            g' <- pruneMetas rootMetaId vars g
            let vars' = Set.union vars (Set.fromList (patternBindings pat))
            pure (acc ++ [PatGuard pat g'], vars')
        pruneStmt vars (Definition p n mTy e) =
            Definition p n <$> traverse (pruneMetas rootMetaId vars) mTy <*> pruneMetas rootMetaId vars e
        pruneStmt vars (FunctionDefinition p n mTy cs) =
            FunctionDefinition p n <$> traverse (pruneMetas rootMetaId vars) mTy <*> traverse (pruneClause vars) cs
        pruneStmt vars (FunctionClause c) =
            FunctionClause <$> pruneClause vars c
        pruneStmt vars (TypeSignature n ty) =
            TypeSignature n <$> pruneMetas rootMetaId vars ty
        pruneStmt _ otherStmt = pure otherStmt
        pruneClause vars (Clause n pats rhss ws) = do
            let clauseVars = Set.union vars (Set.fromList (concatMap patternBindings pats ++ concatMap statementBindings ws))
            rhss' <- traverse (pruneRhs clauseVars) rhss
            ws' <- traverse (pruneStmt clauseVars) ws
            pure (Clause n pats rhss' ws')
    Annotation t ty -> Annotation <$> pruneMetas rootMetaId validVars t <*> pruneMetas rootMetaId validVars ty
    ByRun inner -> ByRun <$> pruneMetas rootMetaId validVars inner
    Located sp inner -> Located sp <$> pruneMetas rootMetaId validVars inner
    Projection term fld -> Projection <$> pruneMetas rootMetaId validVars term <*> pure fld
    RecordLiteral r flds ->
        RecordLiteral r <$> traverse (\(f, v) -> (,) f <$> pruneMetas rootMetaId validVars v) flds
    Tuple elems -> Tuple <$> traverse (pruneMetas rootMetaId validVars) elems
    other -> pure other

{- | solve a metavariable that is applied to distinct variables by a function of those variables.
the right side may only mention them and what the metavariable had in scope. a metavariable inside it
must not depend on one of the applied variables: it becomes a parameter of the solution, which every
use replaces by another argument.
-}
solvePattern :: Context -> Int -> [(Visibility, Identifier)] -> Expression -> Elab ()
solvePattern ctx mId spine rhs = do
    zonkedRhs <- zonk rhs
    if occursIn mId zonkedRhs
        then throwError (OccursCheckFailed mId zonkedRhs)
        else do
            reg <- gets metaRegistry
            let allowedVars = case Map.lookup mId reg of
                    Just info -> Map.keysSet (contextTypes (metaInfoContext info))
                    Nothing -> Map.keysSet (contextTypes ctx)
                spineVarSet = Set.fromList (map snd spine)
                validVars = Set.union allowedVars spineVarSet
                rhsFreeVars = freeVariables zonkedRhs
                escapingVars = Set.difference rhsFreeVars validVars
            case Set.lookupMin escapingVars of
                Just escaped ->
                    throwError (ScopeEscapeFailed mId escaped zonkedRhs)
                Nothing -> do
                    prunedRhs <- pruneMetas mId allowedVars zonkedRhs
                    reZonkedRhs <- zonk prunedRhs
                    if occursIn mId reZonkedRhs
                        then throwError (OccursCheckFailed mId reZonkedRhs)
                        else do
                            let origin = maybe ctx metaInfoContext (Map.lookup mId reg)
                            recordSolution (readsDifferently ctx origin) mId (foldr abstractParameter reZonkedRhs spine)

{- | stores the solution of a metavariable. the flag tells that it was found where a variable of the metavariable
has another type or value, as in a branch of a match, so its type there says nothing about the place
where the metavariable stands. such a solution is compared with the type later, when both are known.
-}
recordSolution :: Bool -> Int -> Expression -> Elab ()
recordSolution isForeign metaId solution =
    modify
        ( \s ->
            s
                { metaSubst = Map.insert metaId solution (metaSubst s)
                , solutionsChecked = False
                , foreignSolutions = if isForeign then Set.insert metaId (foreignSolutions s) else foreignSolutions s
                }
        )

-- | tell whether a scope gives a variable of another scope a different type or value, or does not have it.
readsDifferently :: Context -> Context -> Bool
readsDifferently scope origin = any differs (contextLocals origin)
  where
    differs name = differsIn contextValues name || differsIn contextTypes name
    differsIn table name = Map.lookup name (table scope) /= Map.lookup name (table origin)

{- | a function of one variable of the scope, whose parameter has a number of its own.
the variable stays in scope, so the parameter must differ from it, or an expression that mentions the
variable could be captured when it is put below the function.
-}
abstractParameter :: (Visibility, Identifier) -> Expression -> Expression
abstractParameter (visibility, name) body = Lambda visibility parameter Nothing (substitute name (Variable parameter) body)
  where
    parameter = freshLocalIdentifier name (freeVariables body)

{- | the type of an application: the codomain of the function with the argument in the place of the parameter.

an unsolved metavariable of the codomain that was made where the parameter was in scope could later
be solved by an expression that mentions the parameter, and the argument would not be put there. two
applications to different arguments would then have one type. such a metavariable is first replaced
by one that cannot mention the parameter.
-}
applyCodomain :: Identifier -> Expression -> Expression -> Elab Expression
applyCodomain parameter argument codomain
    | null (orderedMetaIds codomain) = pure (substitute parameter argument codomain)
    | otherwise = do
        settled <- zonk codomain
        mapM_ (forgetVariable parameter) (List.nub (orderedMetaIds settled))
        substitute parameter argument <$> zonk settled

-- | replaces an unsolved metavariable by one that was made without a variable, when it was made where that variable was in scope.
forgetVariable :: Identifier -> Int -> Elab ()
forgetVariable name metaId = do
    registry <- gets metaRegistry
    case Map.lookup metaId registry of
        Just info
            | context <- metaInfoContext info
            , Map.member name (contextTypes context) -> do
                expected <- zonk (metaInfoExpected info)
                when (Set.member name (freeVariables expected)) (throwError (ScopeEscapeFailed metaId name expected))
                replacement <- freshMetaId
                recordMeta (metaIsUserHole info) replacement (metaInfoName info) context{contextTypes = Map.delete name (contextTypes context), contextLocals = filter (/= name) (contextLocals context)} expected
                when (metaIsDeclared info) (markMetaDeclared replacement)
                recordSolution False metaId (MetaVar replacement)
        _ -> pure ()

{- | reads the names that a body takes from its signature.
a type variable that a signature mentions and does not bind is bound by the checker, so the body
knows it by its spelling alone. an inner parameter hides an outer one with the same spelling, and a
name that the context has is not one of them.
-}
nameSignatureParameters :: Context -> Expression -> Expression -> Expression
nameSignatureParameters context signature body = foldl nameParameter body (reverse (implicitParameters signature))
  where
    nameParameter current parameter
        | Map.member spelling (contextTypes context) = current
        | otherwise = substitute spelling (Variable parameter) current
      where
        spelling = Identifier (unIdentifier parameter)
    implicitParameters expression = case stripLocated expression of
        Pi visibility parameter _ codomain -> [parameter | visibility /= Explicit] ++ implicitParameters codomain
        _ -> []

-- | replaces every free occurrence of a name, respecting shadowing binders.
rewriteSelfReferences :: Identifier -> Expression -> Expression -> Expression
rewriteSelfReferences self replacement = go
  where
    go expr = case expr of
        Variable ident | ident == self -> replacement
        Application vis f a -> Application vis (go f) (go a)
        Lambda vis p mTy body
            | p == self -> Lambda vis p (fmap go mTy) body
            | otherwise -> Lambda vis p (fmap go mTy) (go body)
        Pi vis p dom cod
            | p == self -> Pi vis p (go dom) cod
            | otherwise -> Pi vis p (go dom) (go cod)
        Let p mTy def body
            | p == self -> Let p (fmap go mTy) (go def) body
            | otherwise -> Let p (fmap go mTy) (go def) (go body)
        Case target motive branches ->
            Case (go target) (fmap (\(mv, mt) -> (mv, if mv == self then mt else go mt)) motive) (map goBranch branches)
        Annotation t ty -> Annotation (go t) (go ty)
        ByRun inner -> ByRun (go inner)
        Located sp inner -> Located sp (go inner)
        Projection t fld -> Projection (go t) fld
        RecordLiteral r flds -> RecordLiteral r [(f, go v) | (f, v) <- flds]
        Tuple elems -> Tuple (map go elems)
        other -> other
    goBranch branch@(CaseBranch pat rhss wheres)
        | self `elem` (patternBindings pat ++ concatMap statementBindings wheres) = branch
        | otherwise = CaseBranch pat (map goRhs rhss) (map goStatement wheres)
    -- guards scope left to right: a pattern guard that binds the name hides
    -- it from the guards after it and from the body.
    goRhs (GuardedRhs guards body) = goGuards guards body
    goGuards guards body = case guards of
        [] -> GuardedRhs [] (go body)
        BoolGuard condition : rest -> prepend (BoolGuard (go condition)) (goGuards rest body)
        PatGuard pat scrutinee : rest
            | self `elem` patternBindings pat -> GuardedRhs (PatGuard pat (go scrutinee) : rest) body
            | otherwise -> prepend (PatGuard pat (go scrutinee)) (goGuards rest body)
    prepend guard (GuardedRhs rest body) = GuardedRhs (guard : rest) body
    goClause clause@(Clause name patterns rhss wheres)
        | self `elem` (concatMap patternBindings patterns ++ concatMap statementBindings wheres) = clause
        | otherwise = Clause name patterns (map goRhs rhss) (map goStatement wheres)
    goTyped (visibility, name, ty) = (visibility, name, go ty)
    goField (RecordField name ty) = RecordField name (go ty)
    goMethod (name, clauses) = (name, map goClause clauses)
    goStatement statement = case statement of
        TypeSignature name ty -> TypeSignature name (go ty)
        Definition partial name annotation body -> Definition partial name (fmap go annotation) (go body)
        FunctionClause clause -> FunctionClause (goClause clause)
        FunctionDefinition partial name annotation clauses -> FunctionDefinition partial name (fmap go annotation) (map goClause clauses)
        Evaluation expression -> Evaluation (go expression)
        DataDeclaration name params kind constructors derived ->
            DataDeclaration name (map goTyped params) (go kind) [(constructor, go ty) | (constructor, ty) <- constructors] derived
        TypeAlias name params body -> TypeAlias name (map goTyped params) (go body)
        RecordDeclaration name params kind fields constructor derived ->
            RecordDeclaration name (map goTyped params) (go kind) (map goField fields) constructor derived
        ClassDeclaration name supers params kind fields methods ->
            ClassDeclaration name (map go supers) [(visibility, parameter, fmap go ty) | (visibility, parameter, ty) <- params] (go kind) (map goField fields) (map goMethod methods)
        InstanceDeclaration name params instanceHead methods ->
            InstanceDeclaration name (map goTyped params) (go instanceHead) (map goMethod methods)
        FixityDeclaration{} -> statement
        ModuleHeader _ -> statement
        ImportStmt{} -> statement
