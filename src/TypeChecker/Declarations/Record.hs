{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-11-29
-- modified: 2026-12-27

module TypeChecker.Declarations.Record (
    checkRecordDeclaration,
    stripRecordParameters,
    checkClassDeclaration,
    checkClassDefaults,
    checkInstanceDeclaration,
    instancesOverlap,
) where

import AST
import Control.Monad (foldM, forM, forM_, when)
import Control.Monad.State.Strict (get, gets, lift, put)
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe)
import qualified Data.Set as Set
import qualified Data.Text as Text
import Evaluation.Value (deleteVar, environmentLookup, insertVar)
import PatternMatch (compileClauses)
import Pretty (prettyExpression, prettyIdentifier)
import SourceResolution (expressionIdentifiers, resolveStatement)
import Substitution (freeVariables, freshLocalIdentifier, substitute, substituteAll)
import TypeChecker.Declarations.Definition (elaborateDeclaredType, finishElaborationStrict)
import TypeChecker.Elaboration (checkElab, checkIsType, synthesizeElab)
import TypeChecker.Meta (applyCodomain, freshMeta, nameSignatureParameters, solvePattern, unfoldApp, zonk)
import TypeChecker.Operators (requirePrimitiveNegation)
import TypeChecker.Termination (checkInstanceTerminationElab, checkPositive, checkTerminationElab)
import TypeChecker.Types (
    Context (..),
    DataInfo (..),
    Elab,
    ElabState (..),
    TypeDiagnostic,
    TypeError (..),
    UnivConstraint (..),
    catchElab,
    claimGlobalNames,
    definedAsTrue,
    extendContextDefinition,
    extendContextMutualDefinitions,
    extendContextType,
    localTrace,
    mergeRunFacts,
    plainDiagnostic,
    reserveNumbers,
    runElab,
    storeConstructor,
    storeData,
    storeGlobalType,
    storeRecord,
    throwError,
    weakHeadNormalType,
 )
import TypeChecker.Unify (resolveInstance, unify)
import TypeChecker.Universe (addUnivConstraint, checkConstructorUniverse, extractUniverse, levelValue, peelIndexTelescope, solveUnivConstraints, universeLevelToInt)

-- | reject computational fields in proposition-valued records.
checkPropRecordFields :: Identifier -> Context -> [RecordField] -> Elab ()
checkPropRecordFields _ _ [] = pure ()
checkPropRecordFields typeName context (field : remaining) = do
    (fieldType, fieldSort) <- checkIsType context (recordFieldType field)
    sortLevel <- extractUniverse context fieldSort
    when
        (sortLevel /= PropLevel)
        ( throwError
            ( UniverseInconsistency
                ( "proposition-valued record '"
                    <> unIdentifier typeName
                    <> "' has non-proof field '"
                    <> unIdentifier (recordFieldName field)
                    <> "'"
                )
            )
        )
    checkPropRecordFields typeName (extendContextType (recordFieldName field) fieldType context) remaining

checkRecordDeclaration ::
    Context ->
    Visibility ->
    Identifier ->
    [(Visibility, Identifier, Expression)] ->
    Expression ->
    [RecordField] ->
    Maybe Identifier ->
    Either TypeDiagnostic Context

{- | resolves source binders before checking a record declaration.
the public entry point accepts raw syntax and remains safe for pre-resolved input.
-}
checkRecordDeclaration context dictVisibility recName params univ fields mConName = do
    let conName = fromMaybe (Identifier ("mk" <> unIdentifier recName)) mConName
    _ <- claimGlobalNames [recName, conName] context
    case resolveStatement (RecordDeclaration recName params univ fields mConName []) of
        RecordDeclaration resolvedName resolvedParams resolvedUniverse resolvedFields resolvedConstructor _ ->
            checkRecordDeclarationResolved context dictVisibility resolvedName resolvedParams resolvedUniverse resolvedFields resolvedConstructor
        _ -> Left (plainDiagnostic (CannotSynthesizeType (Variable recName)))

{- | checks a declaration after source-level parameter identities are assigned.
all stored parameter references must refer to the resolved telescope binders.
-}
checkRecordDeclarationResolved ::
    Context ->
    Visibility ->
    Identifier ->
    [(Visibility, Identifier, Expression)] ->
    Expression ->
    [RecordField] ->
    Maybe Identifier ->
    Either TypeDiagnostic Context
checkRecordDeclarationResolved context dictVisibility recName params univ fields mConName =
    let traceMsg = "while checking record declaration '" <> prettyIdentifier recName <> "'"
        conName = fromMaybe (Identifier ("mk" <> unIdentifier recName)) mConName
     in runElab
            context
            ( localTrace traceMsg $
                do
                    reserveNumbers (concatMap expressionIdentifiers (univ : [domain | (_, _, domain) <- params] ++ map recordFieldType fields))
                    when
                        ( any (\(_, parameterName, _) -> unIdentifier parameterName == unIdentifier recName) params
                            || any ((== unIdentifier recName) . unIdentifier . recordFieldName) fields
                        )
                        (throwError (InvalidConstructorReturnType recName conName (Variable recName)))
                    (elabParams, paramOnlyCtx) <- elaborateRecordParams context params
                    (elabUniv, _) <- checkIsType paramOnlyCtx univ
                    (indices, lvl) <- peelIndexTelescope paramOnlyCtx elabUniv
                    when
                        (any (\(_, p, _) -> p == recName) indices)
                        (throwError (InvalidConstructorReturnType recName conName (Variable recName)))
                    let elabAllArgs = elabParams ++ indices
                        typeConType = foldr (\(vis, p, ty) codom -> Pi vis p ty codom) (Universe lvl) elabAllArgs
                    _ <- checkIsType context typeConType
                    let contextWithType = extendContextType recName typeConType context
                        paramContext =
                            foldr
                                (\(_, p, ty) ctx -> extendContextType p ty ctx)
                                contextWithType
                                elabAllArgs
                    when (lvl == PropLevel) (checkPropRecordFields recName paramContext fields)
                    let conAppArgs = map (\(_, p, _) -> Variable p) elabAllArgs
                        conApp = foldl (\acc x -> Application Explicit acc x) (Variable recName) conAppArgs
                        conRawType =
                            foldr
                                (\field acc -> Pi Explicit (recordFieldName field) (recordFieldType field) acc)
                                conApp
                                fields
                    (rawConType, constructorUniverse) <- synthesizeElab paramContext conRawType
                    elabConType <- zonk rawConType
                    checkPositive paramContext recName elabConType
                    conLevel <- extractUniverse paramContext constructorUniverse
                    case levelValue conLevel of
                        Just cLevel
                            | dictVisibility == Instance && cLevel > universeLevelToInt lvl ->
                                lift (checkRecordDeclaration context dictVisibility recName elabParams (Universe (UFixed cLevel)) fields mConName)
                        _ -> do
                            checkConstructorUniverse paramContext recName conName lvl constructorUniverse
                            finishElaborationStrict
                            solveUnivConstraints
                            -- everything below is stored, so it is built from types without a solved metavariable.
                            storedParams <- traverse zonkParameter elabParams
                            storedIndices <- traverse zonkParameter indices
                            resolvedConType <- zonk elabConType
                            resolvedUniv <- zonk elabUniv
                            let storedArgs = storedParams ++ storedIndices
                                storedTypeConType = foldr (\(vis, p, ty) codom -> Pi vis p ty codom) (Universe lvl) storedArgs
                                fullConType =
                                    foldr (\(_, p, ty) codom -> Pi Implicit p ty codom) resolvedConType storedArgs
                                conVars = map recordFieldName fields
                                elabFieldTypes = projectedFieldTypes fieldProjections resolvedConType
                                recVar =
                                    freshLocalIdentifier
                                        (Identifier "record")
                                        (Set.fromList ([recName] ++ map (\(_, p, _) -> p) elabAllArgs ++ map recordFieldName fields))
                                fieldProjections =
                                    [ Application
                                        dictVisibility
                                        (foldl (Application Implicit) (Variable (fieldFunctionName recName (recordFieldName field))) conAppArgs)
                                        (Variable recVar)
                                    | field <- fields
                                    ]
                                projectionFor (field, fieldType) =
                                    let branch = CaseBranch (PatCon conName (map PatVar conVars)) [GuardedRhs [] (Variable (recordFieldName field))] []
                                        body = Lambda dictVisibility recVar Nothing (Case (Variable recVar) Nothing [branch])
                                        value = foldr (\(_, p, _) b -> Lambda Implicit p Nothing b) body elabAllArgs
                                        ty =
                                            foldr
                                                (\(_, p, t) b -> Pi Implicit p t b)
                                                (Pi dictVisibility recVar (foldl (Application Explicit) (Variable recName) conAppArgs) fieldType)
                                                storedArgs
                                     in (recordFieldName field, ty, value)
                                -- each field function also has an internal name
                                -- that projections use and local variables cannot shadow.
                                projectionBindings =
                                    concatMap
                                        (projectionBindingsFor ctxWithCon recName)
                                        (map projectionFor (zip fields elabFieldTypes))
                                internalNames = [fieldFunctionName recName (recordFieldName field) | field <- fields]
                                ctxWithCon =
                                    storeConstructor conName fullConType (storeGlobalType recName storedTypeConType paramContext)
                                ctxWithProjections =
                                    foldr
                                        ( \(fieldName, fieldType, fieldValue) ctx ->
                                            extendContextDefinition fieldName fieldType fieldValue ctx
                                        )
                                        ctxWithCon
                                        projectionBindings
                            when (length elabFieldTypes /= length fields) (throwError (InvalidConstructorReturnType recName conName resolvedConType))
                            let recInfo =
                                    RecordInfo
                                        { recordName = recName
                                        , recordParams = storedParams
                                        , recordUniverse = resolvedUniv
                                        , recordFields = zipWith (\field fieldType -> field{recordFieldType = fieldType}) fields (projectedFieldTypes (map (Variable . recordFieldName) fields) resolvedConType)
                                        , recordConName = conName
                                        }
                                finalContext =
                                    (storeRecord recName recInfo . storeData recName (DataInfo storedParams storedIndices resolvedUniv [(conName, resolvedConType)]) $ stripRecordParameters (map (\(_, p, _) -> p) elabAllArgs) context ctxWithProjections)
                                        { contextHidden =
                                            foldr Set.insert (contextHidden ctxWithProjections) internalNames
                                        }
                            pure finalContext
            )
  where
    zonkParameter (visibility, parameter, kind) = (,,) visibility parameter <$> zonk kind

    elaborateRecordParams currentCtx [] = pure ([], currentCtx)
    elaborateRecordParams currentCtx ((vis, p, ty) : rest) = do
        (elabTy, _) <- checkIsType currentCtx ty
        (elabRest, finalCtx) <- elaborateRecordParams (extendContextType p elabTy currentCtx) rest
        pure ((vis, p, elabTy) : elabRest, finalCtx)

{- | registers a record selector without replacing an existing global name.
the record-specific selector remains available through its generated identity.
-}
projectionBindingsFor :: Context -> Identifier -> (Identifier, Expression, Expression) -> [(Identifier, Expression, Expression)]
projectionBindingsFor context recName binding@(fieldName, fieldType, fieldValue) =
    let internalBinding = (fieldFunctionName recName fieldName, fieldType, fieldValue)
     in case claimGlobalNames [fieldName] context of
            Right _ -> [binding, internalBinding]
            Left _ -> [internalBinding]

{- | the type of each field of a record, over the record itself.
the type of a constructor binds the fields one after another. each one is replaced by its projection
from the record in the types of the later fields, so no field is left free there.
-}
projectedFieldTypes :: [Expression] -> Expression -> [Expression]
projectedFieldTypes (projection : laterProjections) (Pi _ field fieldType rest) =
    fieldType : projectedFieldTypes laterProjections (substitute field projection rest)
projectedFieldTypes _ _ = []

{- | validates class defaults when the class declaration is checked.
the checked expressions are not stored; instances continue checking defaults independently.
-}
checkClassDefaults :: Context -> Identifier -> [(Identifier, Expression)] -> Either TypeDiagnostic ()
checkClassDefaults _ _ [] = Right ()
checkClassDefaults context className defaults = do
    info <- maybe (Left (plainDiagnostic (UnboundVariable className))) Right (Map.lookup className (contextRecords context))
    _ <-
        runElab context $
            localTrace ("while checking defaults for class '" <> prettyIdentifier className <> "'") $ do
                let parameters = recordParams info
                    parameterContext = foldl extendParameter context parameters
                    classType = foldl applyClassParameter (Variable className) parameters
                    localNames = Set.fromList (contextLocals parameterContext ++ map recordFieldName (recordFields info))
                    superclassFields = Set.fromList (Map.findWithDefault [] className (contextClassSuperclasses context))
                    dictionaryName = freshLocalIdentifier (Identifier "classDefault") localNames
                    dictionaryContext = extendContextType dictionaryName classType parameterContext
                defaultContext <- foldM (specializeField parameterContext parameters dictionaryName superclassFields) dictionaryContext (recordFields info)
                checkedBodies <-
                    forM defaults $ \(method, body) -> do
                        when (method `Set.notMember` Set.fromList (map recordFieldName (recordFields info))) (throwError (UnknownField method className))
                        methodExpected <- maybe (throwError (UnknownField method className)) pure (Map.lookup method (contextTypes defaultContext))
                        checkElab defaultContext body methodExpected
                finishElaborationStrict
                traverse zonk checkedBodies
    pure ()
  where
    {- \| adds a class parameter as an unknown local value.
    earlier parameters stay in scope for dependent parameter types.
    -}
    extendParameter current (_, parameter, parameterType) = extendContextType parameter parameterType current

    {- \| applies a class parameter to the class type constructor.
    class dictionary types use explicit type-constructor applications.
    -}
    applyClassParameter applied (_, parameter, _) = Application Explicit applied (Variable parameter)

    {- \| instantiates one implicit class parameter in a field selector type.
    substitution follows the selector's binder identity, not its spelling.
    -}
    applyParameter currentContext methodType (_, parameter, _) = do
        zonkedType <- zonk methodType
        case weakHeadNormalType currentContext zonkedType of
            Pi Implicit binder _ codomain -> applyCodomain binder (Variable parameter) codomain
            other -> throwError (ExpectedFunctionType other)

    {- \| applies the unknown local class dictionary to a selector type.
    a selector without its instance binder is rejected.
    -}
    applyDictionary currentContext dictionaryName methodType = do
        zonkedType <- zonk methodType
        case weakHeadNormalType currentContext zonkedType of
            Pi Instance binder _ codomain -> applyCodomain binder (Variable dictionaryName) codomain
            other -> throwError (ExpectedFunctionType other)

    {- \| specializes a method selector to the local unknown dictionary.
    superclass selectors stay intact so ordinary superclass search can use them.
    -}
    specializeField parameterContext parameters dictionaryName superclassFields currentContext field = do
        let fieldName = recordFieldName field
        if Set.member fieldName superclassFields
            then pure currentContext
            else do
                fieldType <- maybe (throwError (UnknownField fieldName className)) pure (Map.lookup fieldName (contextTypes context))
                parameterizedType <- foldM (applyParameter parameterContext) fieldType parameters
                methodType <- applyDictionary parameterContext dictionaryName parameterizedType
                let parameterArguments = [Variable parameter | (_, parameter, _) <- parameters]
                    selector = foldl (Application Implicit) (Variable fieldName) parameterArguments
                    methodValue = Application Instance selector (Variable dictionaryName)
                pure (extendContextDefinition fieldName methodType methodValue currentContext)

stripRecordParameters :: [Identifier] -> Context -> Context -> Context
stripRecordParameters parameters outer inner =
    inner
        { contextTypes = restore contextTypes
        , contextValues = restore contextValues
        , contextEnv = restoreEnvironment contextEnv
        , contextRuntimeEnv = restoreEnvironment contextRuntimeEnv
        , contextLocals = contextLocals outer
        }
  where
    restore getter = foldr (restoreOne getter) (getter inner) parameters
    restoreEnvironment getter = foldr (restoreEnvironmentOne getter) (getter inner) parameters
    restoreOne getter name current =
        case Map.lookup name (getter outer) of
            Just original -> Map.insert name original current
            Nothing -> Map.delete name current
    restoreEnvironmentOne getter name current =
        case environmentLookup name (getter outer) of
            Just original -> insertVar name original current
            Nothing -> deleteVar name current

checkClassDeclaration ::
    Context ->
    Identifier ->
    [Expression] ->
    [(Visibility, Identifier, Maybe Expression)] ->
    [RecordField] ->
    Either TypeDiagnostic Context

{- | resolves class parameter binders before elaborating class fields.
references in superclasses and methods share identities with the class telescope.
-}
checkClassDeclaration context name superclasses rawParams rawFields = do
    let conName = Identifier ("mk" <> unIdentifier name)
    _ <- claimGlobalNames (name : conName : map recordFieldName rawFields) context
    case resolveStatement (ClassDeclaration name superclasses rawParams (Universe TypeLevel) rawFields []) of
        ClassDeclaration resolvedName resolvedSupers resolvedParams _ resolvedFields _ ->
            checkClassDeclarationResolved context resolvedName resolvedSupers resolvedParams resolvedFields
        _ -> Left (plainDiagnostic (CannotSynthesizeType (Variable name)))

{- | elaborates a class after source binders have stable local identities.
the method telescope and generated dictionary use the same resolved binders.
-}
checkClassDeclarationResolved ::
    Context ->
    Identifier ->
    [Expression] ->
    [(Visibility, Identifier, Maybe Expression)] ->
    [RecordField] ->
    Either TypeDiagnostic Context
checkClassDeclarationResolved context name superclasses rawParams rawFields = do
    (elabParams, elabSupers, elabMethods) <-
        runElab context $
            localTrace ("while checking class declaration '" <> prettyIdentifier name <> "'") $ do
                (paramBinders, paramCtx) <- elaborateClassParams context rawParams
                let placeholderType = foldr (\(vis, p, ty) codom -> Pi vis p ty codom) (Universe TypeLevel) paramBinders
                    ctxWithClass = extendContextType name placeholderType paramCtx
                elabSups <- traverse (fmap fst . checkIsType ctxWithClass) superclasses
                let scopedSuperFields =
                        [ RecordField (superFieldName idx supType) supType
                        | (idx, supType) <- zip [0 :: Int ..] elabSups
                        ]
                    methodContext = foldl extendClassField paramCtx scopedSuperFields
                elabFlds <- elaborateClassFields methodContext rawFields
                rawParamsFinal <- traverse (defaultParamKind paramCtx) paramBinders
                solveUnivConstraints
                finalParams <- traverse (\(vis, p, k) -> (,,) vis p <$> zonk k) rawParamsFinal
                finalSups <- traverse zonk elabSups
                finalFlds <- traverse (\(RecordField mName mTy) -> RecordField mName <$> zonk mTy) elabFlds
                pure (finalParams, finalSups, finalFlds)
    let superFields =
            [ RecordField (superFieldName idx supType) supType
            | (idx, supType) <- zip [0 :: Int ..] elabSupers
            ]
    updated <- checkRecordDeclaration context Instance name elabParams (Universe TypeLevel) (superFields ++ elabMethods) Nothing
    pure
        updated
            { contextClassSuperclasses = Map.insert name (map recordFieldName superFields) (contextClassSuperclasses updated)
            }
  where
    -- | elaborates class parameters in order and extends the context for later kinds.
    elaborateClassParams ctx [] = pure ([], ctx)
    elaborateClassParams ctx ((vis, p, mKind) : rest) = do
        kindExpr <- case mKind of
            Just k -> fst <$> checkIsType ctx k
            Nothing -> freshMeta ctx (Universe (typeLevelAt 1))
        (restBinders, finalCtx) <- elaborateClassParams (extendContextType p kindExpr ctx) rest
        pure ((vis, p, kindExpr) : restBinders, finalCtx)

    -- | defaults an unresolved parameter kind to the type universe.
    defaultParamKind ctx (vis, p, kindExpr) = do
        fixedKind <- defaultKindMetas ctx kindExpr
        pure (vis, p, fixedKind)

    -- | elaborates method types under earlier methods and superclass fields.
    elaborateClassFields _ [] = pure []
    elaborateClassFields ctx (RecordField fieldName fieldType : rest) = do
        let referencedNames = freeVariables fieldType
            laterMethods =
                [ recordFieldName laterField
                | laterField <- rest
                , Set.member (recordFieldName laterField) referencedNames
                ]
        case laterMethods of
            laterMethod : _ -> throwError (MethodDeclaredLater laterMethod name)
            [] -> do
                elaboratedType <- elaborateDeclaredType ctx fieldType
                elaboratedRest <- elaborateClassFields (extendClassField ctx (RecordField fieldName elaboratedType)) rest
                pure (RecordField fieldName elaboratedType : elaboratedRest)

    -- | adds one class field type to the context without a value.
    extendClassField ctx (RecordField fieldName fieldType) = extendContextType fieldName fieldType ctx

    -- | replaces unresolved universe metavariables with the type universe.
    defaultKindMetas ctx expr = do
        z <- zonk expr
        case z of
            MetaVar mId -> do
                solvePattern ctx mId [] (Universe TypeLevel)
                pure (Universe TypeLevel)
            Universe level@(UVar _) -> do
                addUnivConstraint (ULeq level TypeLevel)
                pure (Universe TypeLevel)
            Pi vis p dom cod ->
                Pi vis p <$> defaultKindMetas ctx dom <*> defaultKindMetas (extendContextType p dom ctx) cod
            Application vis f a ->
                Application vis <$> defaultKindMetas ctx f <*> defaultKindMetas ctx a
            other -> pure other

    -- | creates the hidden field name for a superclass dictionary.
    superFieldName idx supType =
        let supHead = case fst (unfoldApp supType) of
                Variable n -> unIdentifier n
                _ -> "super"
         in Identifier ("_super_" <> unIdentifier name <> "_" <> Text.pack (show idx) <> "_" <> supHead)

-- | where the body of a method of an instance comes from.
data MethodSource
    = WrittenMethod Expression
    | InheritedDefault Expression

{- | gives the body of a method the names of the instance that it belongs to.
a written body knows the type variables of the instance by their spelling. a default was written in the
class, so it mentions the parameters of the class, and the arguments of the instance take their place.
-}
methodInScope :: Context -> Expression -> (Expression -> Expression) -> MethodSource -> Expression
methodInScope context signature substituteParameters source = case source of
    WrittenMethod body -> nameSignatureParameters context signature body
    InheritedDefault body -> substituteParameters body

{- | checks an instance with its own binding available during field resolution.
recursive method references remain valid only when termination checks succeed.
-}
checkInstanceDeclaration :: Context -> Identifier -> Expression -> [(Identifier, [Clause])] -> Either TypeDiagnostic Context
checkInstanceDeclaration context className headType methods = do
    info <- case Map.lookup className (contextRecords context) of
        Just x -> Right x
        Nothing -> Left (plainDiagnostic (UnboundVariable className))
    let superNames = Set.fromList (Map.findWithDefault [] className (contextClassSuperclasses context))
        methodFields = filter (\f -> Set.notMember (recordFieldName f) superNames) (recordFields info)
        methodFieldNames = Set.fromList (map recordFieldName methodFields)
        suppliedList = [(name, compileClauses (definedAsTrue context) Nothing clauses) | (name, clauses) <- methods]
        supplied = Map.fromList suppliedList
        defaults = Map.fromList (Map.findWithDefault [] className (contextClassDefaults context))
    case filter (`Set.notMember` methodFieldNames) (map fst suppliedList) of
        unknown : _ -> Left (plainDiagnostic (UnknownField unknown className))
        [] -> pure ()
    orderedMethods <-
        traverse
            ( \f -> case Map.lookup (recordFieldName f) supplied of
                Just value -> Right (recordFieldName f, WrittenMethod value)
                Nothing -> maybe (Left (plainDiagnostic (UnknownField (recordFieldName f) className))) (Right . (,) (recordFieldName f) . InheritedDefault) (Map.lookup (recordFieldName f) defaults)
            )
            methodFields
    let instanceName = Identifier ("instance_" <> unIdentifier className <> "_" <> prettyExpression headType)
        instanceType =
            case headType of
                Pi Instance _ _ _ -> headType
                _ -> Application Explicit (Variable className) headType
        traceMsg = "while checking instance '" <> prettyIdentifier className <> "'"
    runElab context $ localTrace traceMsg $ do
        elabInstanceType <- elaborateDeclaredType context instanceType
        checkCoherence context className elabInstanceType
        let selfContext =
                (storeGlobalType instanceName elabInstanceType context)
                    { contextInstances = Map.insertWith (\new old -> old ++ new) className [instanceName] (contextInstances context)
                    , contextActiveDefinitions = Set.insert instanceName (contextActiveDefinitions context)
                    }
        (binders, targetApp, instCtx) <- peelInstanceBinders selfContext elabInstanceType
        let (_, classArgs) = unfoldApp (weakHeadNormalType instCtx targetApp)
            substParams = substituteAll (Map.fromList (zip [p | (_, p, _) <- recordParams info] [arg | (_, arg) <- classArgs]))
            methodMap = Map.fromList [(name, methodInScope instCtx elabInstanceType substParams source) | (name, source) <- orderedMethods]
        resolvedFieldEntries <- resolveFields instCtx substParams methodMap superNames Map.empty (recordFields info)
        let resolvedFields = map snd resolvedFieldEntries
        let conApplied = foldl (Application Implicit) (Variable (recordConName info)) [arg | (_, arg) <- classArgs]
            dictBody = foldl (Application Explicit) conApplied resolvedFields
            fullDict = foldr (\(vis, p, ty) acc -> Lambda vis p (Just ty) acc) dictBody binders
        finishElaborationStrict
        solveUnivConstraints
        zonkedDict <- zonk fullDict
        zonkedType <- zonk elabInstanceType
        zonkedFields <- traverse zonk resolvedFields
        zonkedFieldTypes <- traverse (zonk . fst) resolvedFieldEntries
        rawFacts <- gets elabRunFacts
        zonkedFacts <- traverse (\(factName, factExpr, steps) -> (,,) factName <$> zonk factExpr <*> pure steps) rawFacts
        case classArgs of
            [(_, carrier)] -> requirePrimitiveNegation instCtx className carrier (zip (map recordFieldName (recordFields info)) zonkedFields)
            _ -> pure ()
        let selfReferential = Set.member instanceName (freeVariables zonkedDict)
            projections =
                Map.fromList
                    ( concat
                        [ [(fieldName, fieldName), (fieldFunctionName (recordName info) fieldName, fieldName)]
                        | fieldName <- map recordFieldName (recordFields info)
                        ]
                    )
        if selfReferential
            then checkInstanceTerminationElab instCtx instanceName projections zonkedType (zip3 (map recordFieldName (recordFields info)) zonkedFieldTypes zonkedFields)
            else checkTerminationElab context instanceName zonkedType zonkedDict
        let baseUpdated =
                if selfReferential
                    then extendContextMutualDefinitions [(False, instanceName, zonkedType, zonkedDict)] context
                    else extendContextDefinition instanceName zonkedType zonkedDict context
            updated = mergeRunFacts zonkedFacts baseUpdated
        pure
            updated
                { contextInstances = Map.insertWith (\new old -> old ++ new) className [instanceName] (contextInstances updated)
                }
  where
    -- | checks each field before substituting its value into later field types.
    resolveFields instCtx substParams methodMap superNames substitutions fields = case fields of
        [] -> pure []
        RecordField fieldName fieldType : rest -> do
            let replaceEarlierFields = substituteAll substitutions
            expectedFieldType <- zonk (substParams (replaceEarlierFields fieldType))
            fieldValue <-
                if Set.member fieldName superNames
                    then resolveInstance instCtx expectedFieldType
                    else case Map.lookup fieldName methodMap of
                        Just body -> checkElab instCtx body expectedFieldType
                        Nothing -> throwError (UnknownField fieldName className)
            resolvedRest <- resolveFields instCtx substParams methodMap superNames (Map.insert fieldName fieldValue substitutions) rest
            pure ((expectedFieldType, fieldValue) : resolvedRest)

    peelInstanceBinders ctx ty = do
        z <- zonk ty
        case weakHeadNormalType ctx z of
            Pi vis param dom cod | vis /= Explicit -> do
                let extCtx = extendContextType param dom ctx
                (restBinders, target, finalCtx) <- peelInstanceBinders extCtx cod
                pure ((vis, param, dom) : restBinders, target, finalCtx)
            other -> pure ([], other, ctx)

    checkCoherence ctx clsName newType = do
        let existing = Map.findWithDefault [] clsName (contextInstances ctx)
        forM_ existing $ \existingName ->
            case Map.lookup existingName (contextTypes ctx) of
                Nothing -> pure ()
                Just existingType -> do
                    saved <- get
                    overlaps <-
                        catchElab
                            ( do
                                existingHead <- instantiateHead ctx existingType
                                newHead <- instantiateHead ctx newType
                                unify ctx existingHead newHead
                                pure True
                            )
                            (const (pure False))
                    put saved
                    when overlaps $ do
                        newHead <- instantiateHead ctx newType
                        zHead <- zonk newHead
                        throwError (AmbiguousInstance zHead [existingName])

instancesOverlap :: Context -> Expression -> Expression -> Bool
instancesOverlap ctx ty1 ty2 =
    case runElab ctx (checkPair ty1 ty2) of
        Right res -> res
        Left _ -> False
  where
    checkPair t1 t2 = do
        h1 <- instantiateHead ctx t1
        h2 <- instantiateHead ctx t2
        catchElab (unify ctx h1 h2 >> pure True) (const (pure False))

instantiateHead :: Context -> Expression -> Elab Expression
instantiateHead ctx ty = do
    z <- zonk ty
    case weakHeadNormalType ctx z of
        Pi Implicit param dom cod -> do
            meta <- freshMeta ctx dom
            instantiateHead ctx (substitute param meta cod)
        Pi Instance _ _ cod -> instantiateHead ctx cod
        other -> pure other
