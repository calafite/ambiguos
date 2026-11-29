{-# LANGUAGE OverloadedStrings #-}

module TypeChecker.Declarations.Data
    ( checkDataDeclaration
    , checkMutualDataDeclarations
    , checkMutualDataDeclarationsElab
    ) where

import AST
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Evaluation (Value (..))
import Pretty (prettyIdentifier)
import Substitution (freeVariables)
import TypeChecker.Elaboration (checkElab, checkIsType, synthesizeElab)
import TypeChecker.Mutual (ElabOps (..), elaborateDeclaredTypeWith, freeTypeVariables)
import TypeChecker.Termination (checkPositiveGroup)
import TypeChecker.Types (Context (..), DataInfo (..), Elab, TypeDiagnostic, extendContextType, localTrace, runElab)
import TypeChecker.Universe (checkConstructorUniverse, peelIndexTelescope, solveUnivConstraints)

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
checkMutualDataDeclarations context decls =
    runElab $ do
        finalContext <- checkMutualDataDeclarationsElab context decls
        solveUnivConstraints
        pure finalContext

checkMutualDataDeclarationsElab :: Context -> [DataDeclSpec] -> Elab Context
checkMutualDataDeclarationsElab context decls = do
    let groupNames = Set.fromList [dName | (dName, _, _, _) <- decls]
    prepared <- traverse prepareData decls
    let contextWithTypes =
            foldr
                (\(dName, _, _, _, _, typeConType, _) ctx ->
                    let ctx' = extendContextType dName typeConType ctx
                     in ctx'{contextData = Map.delete dName (contextData ctx')}
                )
                context
                prepared
    checked <- traverse (checkDataGroup groupNames contextWithTypes) prepared
    pure (foldr applyChecked contextWithTypes checked)
  where
    prepareData (dataName, params, univ, constructors) =
        localTrace ("while checking data declaration '" <> prettyIdentifier dataName <> "'") $ do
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
                        (\(cName, cType) ->
                            localTrace
                                ("while checking constructor '" <> prettyIdentifier cName <> "'")
                                (checkCon groupNames dataName elabParams paramContext lvl (cName, cType))
                        )
                        constructors
            let dataInfo = DataInfo elabParams indices elabUniv localConstructors
            pure (dataName, dataInfo, fullConstructors)

    checkCon groupNames dataName elabParams pCtx lvl (cName, cType) = do
        let ops = ElabOps synthesizeElab checkElab checkIsType
            freeVars = freeTypeVariables pCtx cType
        (elabCType, constructorUniverse) <-
            if null freeVars
                then synthesizeElab pCtx cType
                else do
                    elaborated <- elaborateDeclaredTypeWith ops pCtx cType
                    (_, univ) <- checkIsType pCtx elaborated
                    pure (elaborated, univ)
        checkConstructorUniverse pCtx dataName cName lvl constructorUniverse
        checkPositiveGroup pCtx groupNames dataName elabCType
        let usedParams = usedParamsFor elabParams elabCType
            fullConType =
                foldr (\(_, p, ty) codom -> Pi Implicit p ty codom) elabCType usedParams
        pure ((cName, elabCType), (cName, fullConType))

    usedParamsFor ps target = snd (foldr step (freeVariables target, []) ps)
      where
        step param@(_, p, ty) (needed, acc)
            | Set.member p needed = (Set.union needed (freeVariables ty), param : acc)
            | otherwise = (needed, acc)

    applyChecked (dataName, dataInfo, fullConstructors) ctx =
        foldr
            addConstructor
            (ctx{contextData = Map.insert dataName dataInfo (contextData ctx)})
            fullConstructors

    addConstructor (cName, cType) ctx =
        ctx
            { contextTypes = Map.insert cName cType (contextTypes ctx)
            , contextValues = Map.insert cName (Variable cName) (contextValues ctx)
            , contextEnv = Map.insert cName (VCon cName []) (contextEnv ctx)
            , contextRuntimeEnv = Map.insert cName (VCon cName []) (contextRuntimeEnv ctx)
            }
