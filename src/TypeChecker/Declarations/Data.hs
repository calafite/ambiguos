{-# LANGUAGE OverloadedStrings #-}

{-
author: Walter Linhares
created: 2026-11-29
modified: 2026-12-25
-}

module TypeChecker.Declarations.Data (
    checkDataDeclaration,
    checkMutualDataDeclarations,
    checkMutualDataDeclarationsElab,
) where

import AST
import Control.Monad (foldM, unless, when)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Text (Text)
import Pretty (prettyIdentifier)
import SourceResolution (resolveStatements)
import Substitution (freeVariables)
import TypeChecker.BuiltinData (checkListConstructors)
import TypeChecker.Declarations.Definition (finishElaborationStrict)
import TypeChecker.Elaboration (checkElab, checkIsType, synthesizeElab)
import TypeChecker.Meta (unfoldApp, zonk)
import TypeChecker.Mutual (ElabOps (..), elaborateDeclaredTypeWith, freeTypeVariables)
import TypeChecker.RecursiveFields (dataSizes)
import TypeChecker.Termination (checkPositiveGroup)
import TypeChecker.Types (
    Context (..),
    DataInfo (..),
    Elab,
    TypeDiagnostic (..),
    TypeError (..),
    catchElab,
    claimGlobalNames,
    extendContextType,
    liftEither,
    localTrace,
    runElab,
    storeConstructor,
    storeData,
    storeGlobalType,
    throwError,
    weakHeadNormalType,
 )
import TypeChecker.UniformParameters (LimitCause (..), ParameterLimit (..), uniformPrefix)
import TypeChecker.Unify (unify)
import TypeChecker.Universe (checkConstructorUniverse, isPropLevel, peelIndexTelescope, solveUnivConstraints)

type DataDeclSpec =
    (Identifier, [(Visibility, Identifier, Expression)], Expression, [(Identifier, Expression)])

checkDataDeclaration ::
    Context ->
    Identifier ->
    [(Visibility, Identifier, Expression)] ->
    Expression ->
    [(Identifier, Expression)] ->
    Either TypeDiagnostic Context
checkDataDeclaration context dataName params univ constructors =
    checkMutualDataDeclarations context [(dataName, params, univ, constructors)]

checkMutualDataDeclarations :: Context -> [DataDeclSpec] -> Either TypeDiagnostic Context
checkMutualDataDeclarations context decls = do
    _ <-
        claimGlobalNames
            ( [name | (name, _, _, _) <- decls]
                ++ concat [map fst constructors | (_, _, _, constructors) <- decls]
            )
            context
    runElab context $ do
        finalContext <- checkMutualDataDeclarationsElab context decls
        finishElaborationStrict
        solveUnivConstraints
        zonkDeclared finalContext
  where
    zonkDeclared ctx = do
        let dataNames = [dName | (dName, _, _, _) <- decls]
            conNames = [cName | (_, _, _, cons) <- decls, (cName, _) <- cons]
        ctx1 <- foldM zonkTypeEntry ctx (dataNames ++ conNames)
        foldM zonkDataEntry ctx1 dataNames

    zonkTypeEntry ctx name = case Map.lookup name (contextTypes ctx) of
        Nothing -> pure ctx
        Just ty -> do
            zTy <- zonk ty
            pure (storeGlobalType name zTy ctx)

    zonkDataEntry ctx name = case Map.lookup name (contextData ctx) of
        Nothing -> pure ctx
        Just info -> do
            zParams <- traverse (\(vis, p, ty) -> (,,) vis p <$> zonk ty) (dataParams info)
            zIndices <- traverse (\(vis, p, ty) -> (,,) vis p <$> zonk ty) (dataIndices info)
            zUniv <- zonk (dataUniverse info)
            zCons <- traverse (\(cName, cTy) -> (,) cName <$> zonk cTy) (dataConstructors info)
            let zInfo = DataInfo zParams zIndices zUniv zCons
            pure (storeData name zInfo ctx)

{- | checks a mutual data group after claiming its types and constructors.
the guard protects direct elaboration callers as well as the public wrapper.
-}
checkMutualDataDeclarationsElab :: Context -> [DataDeclSpec] -> Elab Context
checkMutualDataDeclarationsElab context decls = do
    let introducedNames =
            [name | (name, _, _, _) <- decls]
                ++ concat [map fst constructors | (_, _, _, constructors) <- decls]
    _ <- liftEither (either (Left . diagError) Right (claimGlobalNames introducedNames context))
    case resolveDataDeclarations decls of
        Just resolvedDeclarations -> checkMutualDataDeclarationsResolved context resolvedDeclarations
        Nothing -> throwError (CannotSynthesizeType (Universe (typeLevelAt 1)))

checkMutualDataDeclarationsResolved :: Context -> [DataDeclSpec] -> Elab Context
checkMutualDataDeclarationsResolved context decls = do
    let groupNames = Set.fromList [dName | (dName, _, _, _) <- decls]
    prepared <- traverse prepareData decls
    checkGroupSort context [(dataName, level) | (dataName, _, _, _, level, _, _) <- prepared]
    let contextWithTypes =
            foldr
                ( \(dName, _, _, _, _, typeConType, _) ctx ->
                    let ctx' = extendContextType dName typeConType ctx
                     in ctx'{contextData = Map.delete dName (contextData ctx')}
                )
                context
                prepared
    checked <- traverse (checkDataGroup groupNames contextWithTypes) prepared
    let finalContext = (foldr applyChecked contextWithTypes checked){contextLocals = contextLocals context}
    mapM_
        (\((_, _, _, _, level, _, _), (dataName, dataInfo, _)) -> checkDemotedParameters finalContext dataName dataInfo level)
        (zip prepared checked)
    pure finalContext
  where
    prepareData (dataName, params, univ, constructors) =
        localTrace ("while checking data declaration '" <> prettyIdentifier dataName <> "'") $ do
            when (dataName == Identifier "Void") (throwError (ReservedDataTypeName dataName))
            (elabParams, paramOnlyCtx) <- elaborateDataParams context params
            (elabUniv, _) <- synthesizeElab paramOnlyCtx univ
            (indices, lvl) <- peelIndexTelescope paramOnlyCtx elabUniv
            let allArgs = elabParams ++ indices
                typeConType = foldr (\(vis, p, ty) codom -> Pi vis p ty codom) (Universe lvl) allArgs
            pure (dataName, elabParams, indices, elabUniv, lvl, typeConType, constructors)

    elaborateDataParams currentCtx [] = pure ([], currentCtx)
    elaborateDataParams currentCtx ((vis, p, ty) : rest) = do
        (elabTy, _) <- checkIsType currentCtx ty
        (elabRest, finalCtx) <- elaborateDataParams (extendContextType p elabTy currentCtx) rest
        pure ((vis, p, elabTy) : elabRest, finalCtx)

    checkDataGroup groupNames ctxWithTypes (dataName, elabParams, indices, elabUniv, lvl, _, constructors) =
        localTrace ("while checking data declaration '" <> prettyIdentifier dataName <> "'") $ do
            let allArgs = elabParams ++ indices
                paramContext =
                    foldr
                        (\(_, p, ty) ctx -> extendContextType p ty ctx)
                        ctxWithTypes
                        allArgs
            (localConstructors, fullConstructors) <-
                unzip
                    <$> traverse
                        ( \(cName, cType) ->
                            localTrace
                                ("while checking constructor '" <> prettyIdentifier cName <> "'")
                                (checkCon groupNames dataName elabParams indices paramContext lvl (cName, cType))
                        )
                        constructors
            let dataInfo = DataInfo elabParams indices elabUniv localConstructors
            checkListConstructors dataName dataInfo
            pure (dataName, dataInfo, fullConstructors)

    checkCon groupNames dataName elabParams indices pCtx lvl (cName, cType) = do
        let ops = ElabOps synthesizeElab checkElab checkIsType
            freeVars = freeTypeVariables pCtx cType
        (rawCType, constructorUniverse) <-
            if null freeVars
                then synthesizeElab pCtx cType
                else do
                    elaborated <- elaborateDeclaredTypeWith ops pCtx cType
                    (_, univ) <- checkIsType pCtx elaborated
                    pure (elaborated, univ)
        elabCType <- zonk rawCType
        checkConstructorUniverse pCtx dataName cName lvl constructorUniverse
        checkPositiveGroup pCtx groupNames dataName elabCType
        validateConstructorReturn pCtx dataName cName elabParams indices elabCType
        let usedParams = usedParametersOf elabParams elabCType
            fullConType =
                foldr (\(_, p, ty) codom -> Pi Implicit p ty codom) elabCType usedParams
        pure ((cName, elabCType), (cName, fullConType))

    validateConstructorReturn pCtx dataName cName elabParams indices elabCType =
        let (resCtx, shadowedConBinder, resultExpr) = peelResult pCtx False elabCType
            (headExpr, resultArgs) = unfoldApp (weakHeadNormalType resCtx resultExpr)
            expectedVisibilities = [vis | (vis, _, _) <- elabParams ++ indices]
            shadowedParam = any (\(_, p, _) -> p == dataName) (elabParams ++ indices)
         in if not shadowedConBinder
                && not shadowedParam
                && headExpr == Variable dataName
                && length resultArgs == length expectedVisibilities
                && map fst resultArgs == expectedVisibilities
                then pure ()
                else throwError (InvalidConstructorReturnType dataName cName resultExpr)
      where
        peelResult ctx shadowed expr = case weakHeadNormalType ctx expr of
            Pi _ p dom codom -> peelResult (extendContextType p dom ctx) (shadowed || p == dataName) codom
            other -> (ctx, shadowed, other)

    applyChecked (dataName, dataInfo, fullConstructors) ctx =
        foldr
            (uncurry storeConstructor)
            (storeData dataName dataInfo ctx)
            fullConstructors

{- | the parameters a constructor type mentions, directly or through the types
of other mentioned parameters, in declaration order. these are the parameters
the constructor takes as leading implicit arguments.
-}
usedParametersOf :: [(Visibility, Identifier, Expression)] -> Expression -> [(Visibility, Identifier, Expression)]
usedParametersOf parameters target = snd (foldr step (freeVariables target, []) parameters)
  where
    step parameter@(_, name, domain) (needed, accepted)
        | Set.member name needed = (Set.union needed (freeVariables domain), parameter : accepted)
        | otherwise = (needed, accepted)

{- | a parameter that changes in the declaration of its group is an index in the
core, and so is every parameter after it. when a constructor mentions such a
parameter it takes it as a field, so its type must fit in the universe of the
datatype. the elaborator reads the parameters as fixed and misses this. a
proposition takes fields of any universe.
-}
checkDemotedParameters :: Context -> Identifier -> DataInfo -> UniverseLevel -> Elab ()
checkDemotedParameters context dataName info level =
    unless (isPropLevel level) (mapM_ checkConstructor (dataConstructors info))
  where
    parameters = dataParams info
    ParameterLimit uniformCount cause = uniformPrefix (dataSizes context) context dataName info
    parameterContext = foldr (\(_, name, domain) ctx -> extendContextType name domain ctx) context parameters
    checkConstructor (constructorName, constructorType) =
        mapM_
            ( \(_, parameterName, domain) ->
                localTrace (demotionHint dataName parameterName cause) $ do
                    (_, domainUniverse) <- checkIsType parameterContext domain
                    checkConstructorUniverse parameterContext dataName constructorName level domainUniverse
            )
            (drop uniformCount (usedParametersOf parameters constructorType))

{- | the note shown when a demoted parameter does not fit: it says why the
parameter counts as a field and what to change, as Lean does for a mismatched
parameter.
-}
demotionHint :: Identifier -> Identifier -> LimitCause -> Text
demotionHint dataName parameterName cause =
    "the parameter '" <> prettyIdentifier parameterName <> "' " <> case cause of
        ChangedInResult constructor -> "follows a parameter that constructor '" <> prettyIdentifier constructor <> "' changes, so it is an index and a field; " <> advice
        ChangedInField constructor held -> "is, or follows, a parameter that constructor '" <> prettyIdentifier constructor <> "' changes in a field of type '" <> prettyIdentifier held <> "', so it is an index and a field; " <> advice
        NotSharedWith partner -> "is, or follows, a parameter that '" <> prettyIdentifier partner <> "' does not have, and '" <> prettyIdentifier partner <> "' and '" <> prettyIdentifier dataName <> "' need each other, so it is an index and a field; give every datatype of the group the same parameters"
        EveryParameterFixed -> "is an index and a field"
  where
    advice = "write the parameters that never change first and the others after the colon, as in data Vec (a :: Type) :: Nat -> Type"

{- | refuse a group whose members live in different sorts.
the members are one inductive definition with one recursor, so a proposition and data, or data of two
universes, cannot need each other.
-}
checkGroupSort :: Context -> [(Identifier, UniverseLevel)] -> Elab ()
checkGroupSort context members = case members of
    (first, firstLevel) : others -> mapM_ (agree first firstLevel) others
    [] -> pure ()
  where
    agree first firstLevel (other, otherLevel) =
        catchElab (unify context (Universe otherLevel) (Universe firstLevel)) (const (throwError (GroupSortMismatch first firstLevel other otherLevel)))

{- | resolves all local binders in a mutual data group.
the statement constructor is preserved, so an unexpected shape is rejected.
-}
resolveDataDeclarations :: [DataDeclSpec] -> Maybe [DataDeclSpec]
resolveDataDeclarations declarations = traverse fromStatement resolvedStatements
  where
    sourceStatements =
        [ DataDeclaration dataName params universe constructors []
        | (dataName, params, universe, constructors) <- declarations
        ]
    resolvedStatements = resolveStatements sourceStatements
    fromStatement (DataDeclaration dataName params universe constructors _) = Just (dataName, params, universe, constructors)
    fromStatement _ = Nothing
