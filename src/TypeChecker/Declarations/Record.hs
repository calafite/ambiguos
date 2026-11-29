{-# LANGUAGE OverloadedStrings #-}

module TypeChecker.Declarations.Record
    ( checkRecordDeclaration
    , stripRecordParameters
    , checkClassDeclaration
    , checkInstanceDeclaration
    ) where

import AST
import Control.Monad.State.Strict (lift)
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe)
import qualified Data.Text as Text
import Evaluation (Value (..))
import PatternMatch (compileClauses)
import Pretty (prettyIdentifier)
import TypeChecker.Declarations.Definition (checkDefinition)
import TypeChecker.Elaboration (synthesizeElab)
import TypeChecker.Termination (checkPositive)
import TypeChecker.Types (Context (..), DataInfo (..), TypeDiagnostic (..), TypeError (..), extendContextDefinition, extendContextType, localTrace, runElab)
import TypeChecker.Universe (checkConstructorUniverse, extractUniverseLevel, peelIndexTelescope, solveUnivConstraints, universeLevelToInt)

checkRecordDeclaration ::
    Context ->
    Visibility ->
    Identifier ->
    [(Visibility, Identifier, Expression)] ->
    Expression ->
    [RecordField] ->
    Maybe Identifier ->
    Either TypeDiagnostic Context
checkRecordDeclaration context dictVisibility recName params univ fields mConName =
    let traceMsg = "while checking record declaration '" <> prettyIdentifier recName <> "'"
     in runElab ( localTrace traceMsg $
                do
                    (elabUniv, _) <- synthesizeElab context univ
                    (indices, lvl) <- peelIndexTelescope context elabUniv
                    let allArgs = params ++ indices
                        typeConType = foldr (\(vis, p, ty) codom -> Pi vis p ty codom) (Universe lvl) allArgs
                        contextWithType = extendContextType recName typeConType context
                        paramContext =
                            foldr
                                (\(_, p, ty) ctx -> extendContextType p ty ctx)
                                contextWithType
                                allArgs
                    let conName = fromMaybe (Identifier ("mk" <> unIdentifier recName)) mConName
                        conAppArgs = map (\(_, p, _) -> Variable p) allArgs
                        conApp = foldl (\acc x -> Application Explicit acc x) (Variable recName) conAppArgs
                        conRawType =
                            foldr
                                (\field acc -> Pi Explicit (recordFieldName field) (recordFieldType field) acc)
                                conApp
                                fields
                    _ <- checkPositive context recName conRawType
                    (elabConType, constructorUniverse) <- synthesizeElab paramContext conRawType
                    constructorLevel <- extractUniverseLevel paramContext constructorUniverse
                    if dictVisibility == Instance && constructorLevel > universeLevelToInt lvl
                        then lift (checkRecordDeclaration context dictVisibility recName params (Universe (UFixed constructorLevel)) fields mConName)
                        else do
                            checkConstructorUniverse paramContext recName conName lvl constructorUniverse
                            let fullConType =
                                    foldr (\(_, p, ty) codom -> Pi Implicit p ty codom) elabConType allArgs
                                conVars = map recordFieldName fields
                                projectionFor field =
                                    let recVar = Identifier "record"
                                        branch = CaseBranch (PatCon conName (map PatVar conVars)) [GuardedRhs [] (Variable (recordFieldName field))] []
                                        body = Lambda dictVisibility recVar Nothing (Case (Variable recVar) Nothing [branch])
                                        value = foldr (\(_, p, _) b -> Lambda Implicit p Nothing b) body allArgs
                                        ty = foldr (\(_, p, t) b -> Pi Implicit p t b)
                                                 (Pi dictVisibility recVar (foldl (Application Explicit) (Variable recName) conAppArgs) (recordFieldType field))
                                                 allArgs
                                     in (recordFieldName field, ty, value)
                                projectionBindings = map projectionFor fields
                                ctxWithCon =
                                    paramContext
                                        { contextTypes = Map.insert conName fullConType (contextTypes paramContext)
                                        , contextValues = Map.insert conName (Variable conName) (contextValues paramContext)
                                        , contextEnv = Map.insert conName (VCon conName []) (contextEnv paramContext)
                                        , contextRuntimeEnv = Map.insert conName (VCon conName []) (contextRuntimeEnv paramContext)
                                        }
                                ctxWithProjections =
                                    foldr (\(fieldName, fieldType, fieldValue) ctx ->
                                            extendContextDefinition fieldName fieldType fieldValue ctx)
                                          ctxWithCon projectionBindings
                            let recInfo =
                                    RecordInfo
                                        { recordName = recName
                                        , recordParams = params
                                        , recordUniverse = elabUniv
                                        , recordFields = fields
                                        , recordConName = conName
                                        }
                                finalContext =
                                    (stripRecordParameters (map (\(_, p, _) -> p) allArgs) context ctxWithProjections)
                                        { contextRecords = Map.insert recName recInfo (contextRecords ctxWithCon)
                                        , contextData =
                                            Map.insert recName (DataInfo params indices elabUniv [(conName, elabConType)]) (contextData ctxWithCon)
                                        }
                            solveUnivConstraints
                            pure finalContext
            )

stripRecordParameters :: [Identifier] -> Context -> Context -> Context
stripRecordParameters parameters outer inner =
    inner
        { contextTypes = restore contextTypes
        , contextValues = restore contextValues
        , contextEnv = restore contextEnv
        , contextRuntimeEnv = restore contextRuntimeEnv
        , contextLocals = contextLocals outer
        }
  where
    restore getter = foldr (restoreOne getter) (getter inner) parameters
    restoreOne getter name current =
        case Map.lookup name (getter outer) of
            Just original -> Map.insert name original current
            Nothing -> Map.delete name current

checkClassDeclaration :: Context -> Identifier -> [(Visibility, Identifier, Expression)] -> [RecordField] -> Either TypeDiagnostic Context
checkClassDeclaration context name params fields =
    checkRecordDeclaration context Instance name params (Universe (UFixed (-1))) fields Nothing

checkInstanceDeclaration :: Context -> Identifier -> Expression -> [(Identifier, [Clause])] -> Either TypeDiagnostic Context
checkInstanceDeclaration context className headType methods = do
    info <- case Map.lookup className (contextRecords context) of
        Just x -> Right x
        Nothing -> Left (TypeDiagnostic Nothing [] (UnboundVariable className))
    let instanceName = Identifier ("instance_" <> unIdentifier className <> "_" <> Text.pack (show headType))
        fields = [(name, compileClauses Nothing clauses) | (name, clauses) <- methods]
        supplied = Map.fromList fields
        defaults = Map.fromList (Map.findWithDefault [] className (contextClassDefaults context))
        ordered = traverse (\f -> case Map.lookup (recordFieldName f) supplied of
                Just value -> Right value
                Nothing -> maybe (Left (TypeDiagnostic Nothing [] (UnknownField (recordFieldName f) className))) Right (Map.lookup (recordFieldName f) defaults)) (recordFields info)
    values <- ordered
    let instanceType =
            case headType of
                Pi Instance _ _ _ -> headType
                _ -> Application Explicit (Variable className) headType
        dict = foldl (Application Explicit) (Variable (recordConName info)) values
    (updated, _, _) <- checkDefinition False context instanceName (Just instanceType) dict
    Right updated { contextInstances = Map.insertWith (++) className [instanceName] (contextInstances updated) }
