{-# LANGUAGE OverloadedStrings #-}

module TypeChecker.Declarations
    ( checkStatement
    , statementNames
    , synthesize
    ) where

import AST (Clause (..), Fixity (..), Identifier (..), RecordField (..), Statement (..), UniverseLevel (..), Visibility (..), Expression (..))
import qualified Data.Map.Strict as Map
import PatternMatch (compileClauses)
import TypeChecker.Declarations.Data (checkDataDeclaration)
import TypeChecker.Declarations.Definition (checkDefinition, checkFunctionDefinition, synthesize)
import TypeChecker.Declarations.Record (checkClassDeclaration, checkInstanceDeclaration, checkRecordDeclaration)
import TypeChecker.Types (Context (..), Goal, TypeDiagnostic, extendContextDefinition)

checkStatement :: Context -> Statement -> Either TypeDiagnostic (Context, [Identifier], [Goal])
checkStatement context statement = case statement of
    DataDeclaration name params universe constructors ->
        withNames (name : map fst constructors) (checkDataDeclaration context name params universe constructors)
    RecordDeclaration name params universe fields constructor ->
        withNames (name : map recordFieldName fields) (checkRecordDeclaration context Explicit name params universe fields constructor)
    TypeAlias name params body ->
        let aliasValue = foldr (\(vis, parameter, parameterType) codomain -> Lambda vis parameter (Just parameterType) codomain) body params
            aliasKind = foldr (\(_, parameter, parameterType) codomain -> Pi Explicit parameter parameterType codomain) (Universe (UFixed (-1))) params
         in Right (extendContextDefinition name aliasKind aliasValue context, [name], [])
    Definition partial name maybeType body ->
        withDefinitionName name (checkDefinition partial context name maybeType body)
    FunctionDefinition partial name maybeType clauses ->
        withDefinitionName name (checkFunctionDefinition partial context name maybeType clauses)
    ClassDeclaration name params _ fields methods ->
        withNames [name] $ do
            updated <- checkClassDeclaration context name params fields
            let defaults =
                    [ (method, compileClauses Nothing clauses)
                    | (method, clauses) <- methods
                    , not (null clauses)
                    ]
            pure updated
                { contextClassDefaults = Map.insert name defaults (contextClassDefaults updated)
                }
    InstanceDeclaration className _params headType methods ->
        withNames [className] (checkInstanceDeclaration context className headType methods)
    Evaluation expression -> do
        (_, _, goals) <- synthesize context expression
        pure (context, [], goals)
    FixityDeclaration associativity precedence operators ->
        let updated = context{contextFixities = foldr (\operator -> Map.insert operator (Fixity associativity precedence)) (contextFixities context) operators}
         in Right (updated, [], [])
    _ -> Right (context, statementNames statement, [])
  where
    withNames names result = do
        updated <- result
        pure (updated, names, [])
    withDefinitionName name result = do
        (updated, _, goals) <- result
        pure (updated, [name], goals)


statementNames :: Statement -> [Identifier]
statementNames statement = case statement of
    FunctionClause (Clause name _ _ _) -> [name]
    _ -> []
