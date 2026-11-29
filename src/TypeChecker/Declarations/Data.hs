{-# LANGUAGE OverloadedStrings #-}

module TypeChecker.Declarations.Data (checkDataDeclaration) where

import AST
import qualified Data.Map.Strict as Map
import Evaluation (Value (..))
import Pretty (prettyIdentifier)
import TypeChecker.Elaboration (synthesizeElab)
import TypeChecker.Termination (checkPositive)
import TypeChecker.Types (Context (..), DataInfo (..), TypeDiagnostic, extendContextType, localTrace, runElab)
import TypeChecker.Universe (checkConstructorUniverse, peelIndexTelescope, solveUnivConstraints)

checkDataDeclaration ::
    Context ->
    Identifier ->
    [(Visibility, Identifier, Expression)] ->
    Expression ->
    [(Identifier, Expression)] ->
    Either TypeDiagnostic Context
checkDataDeclaration context dataName params univ constructors =
    let traceMsg = "while checking data declaration '" <> prettyIdentifier dataName <> "'"
     in runElab ( localTrace traceMsg $
                do
                    (elabUniv, _) <- synthesizeElab context univ
                    (indices, lvl) <- peelIndexTelescope context elabUniv
                    let allArgs = params ++ indices
                        typeConType = foldr (\(vis, p, ty) codom -> Pi vis p ty codom) (Universe lvl) allArgs
                        contextWithType = extendContextType dataName typeConType context
                        paramContext =
                            foldr
                                (\(_, p, ty) ctx -> extendContextType p ty ctx)
                                contextWithType
                                allArgs
                    (localConstructors, fullConstructors) <-
                        unzip
                            <$> traverse
                                ( \(cName, cType) ->
                                    localTrace
                                        ("while checking constructor '" <> prettyIdentifier cName <> "'")
                                        (checkCon paramContext lvl (cName, cType))
                                )
                                constructors
                    let dataInfo = DataInfo params indices elabUniv localConstructors
                        finalContext =
                            foldr
                                addConstructor
                                ( contextWithType
                                    { contextData =
                                        Map.insert dataName dataInfo (contextData contextWithType)
                                    }
                                )
                                fullConstructors
                    solveUnivConstraints
                    pure finalContext
            )
  where
    checkCon pCtx lvl (cName, cType) = do
        (elabCType, constructorUniverse) <- synthesizeElab pCtx cType
        checkConstructorUniverse pCtx dataName cName lvl constructorUniverse
        _ <- checkPositive pCtx dataName elabCType
        let fullConType =
                foldr (\(_, p, ty) codom -> Pi Implicit p ty codom) elabCType params
        pure ((cName, elabCType), (cName, fullConType))
    addConstructor (cName, cType) ctx =
        ctx
            { contextTypes = Map.insert cName cType (contextTypes ctx)
            , contextValues = Map.insert cName (Variable cName) (contextValues ctx)
            , contextEnv = Map.insert cName (VCon cName []) (contextEnv ctx)
            , contextRuntimeEnv = Map.insert cName (VCon cName []) (contextRuntimeEnv ctx)
            }
