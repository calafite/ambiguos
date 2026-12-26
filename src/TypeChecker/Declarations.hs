{-# LANGUAGE OverloadedStrings #-}

{-
author: Walter Linhares
created: 2026-11-16
modified: 2026-12-26
-}

module TypeChecker.Declarations (
    checkStatement,
    checkStatements,
    instancesOverlap,
    statementNames,
    synthesize,
) where

import AST (Clause (..), Expression (Universe), Fixity (..), Identifier (..), RecordField (..), Statement (..), UniverseLevel (TypeLevel), Visibility (..))
import Control.Monad (foldM)
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe)

import PatternMatch (compileClauses)
import SourceResolution (resolveStatement, resolveStatements, separateTelescope)
import TypeChecker.Declarations.Data (checkDataDeclaration, checkMutualDataDeclarations)
import TypeChecker.Declarations.Definition (
    checkDefinition,
    checkFunctionDefinition,
    checkMutualDefinitions,
    checkTypeAlias,
    synthesize,
 )
import TypeChecker.Declarations.Record (checkClassDeclaration, checkClassDefaults, checkInstanceDeclaration, checkRecordDeclaration, instancesOverlap)
import TypeChecker.Deriving (expandDeriving, hasDerivingClause)
import TypeChecker.Mutual (StatementGroup (..), groupMutualStatements)
import TypeChecker.Types (Context (..), Goal, TypeDiagnostic, claimGlobalNames, definedAsTrue)

{- | expands deriving declarations, checks groups in source order, and
accumulates names and goals; returns the first type diagnostic on failure.
-}
checkStatements :: Context -> [Statement] -> Either TypeDiagnostic (Context, [Identifier], [Goal])
checkStatements initialContext statements = do
    expanded <- expandDeriving statements
    let resolved = resolveStatements expanded
    foldM step (initialContext, [], []) (groupMutualStatements resolved)
  where
    -- \| claims one group's names before checking it in the accumulated context.
    step (context, accumulatedNames, accumulatedGoals) group = do
        let allNames = groupNames group
        claimed <- claimGlobalNames allNames context
        checkGroup (claimed, accumulatedNames, accumulatedGoals) group
    -- \| checks one declaration group and accumulates its names and goals.
    checkGroup (context, accumulatedNames, accumulatedGoals) group = case group of
        DataGroup [(name, params, univ, constructors)] -> do
            updated <- checkDataDeclaration context name params univ constructors
            pure (updated, accumulatedNames ++ (name : map fst constructors), accumulatedGoals)
        DataGroup decls -> do
            updated <- checkMutualDataDeclarations context decls
            let names = concat [name : map fst constructors | (name, _, _, constructors) <- decls]
            pure (updated, accumulatedNames ++ names, accumulatedGoals)
        DefinitionGroup [(isPartial, name, maybeType, Left body)] -> do
            (updated, _, goals) <- checkDefinition isPartial context name maybeType body
            pure (updated, accumulatedNames ++ [name], accumulatedGoals ++ goals)
        DefinitionGroup [(isPartial, name, maybeType, Right clauses)] -> do
            (updated, _, goals) <- checkFunctionDefinition isPartial context name maybeType clauses
            pure (updated, accumulatedNames ++ [name], accumulatedGoals ++ goals)
        DefinitionGroup items -> do
            (updated, names, goals) <- checkMutualDefinitions context items
            pure (updated, accumulatedNames ++ names, accumulatedGoals ++ goals)
        SingleStatement stmt -> do
            (updated, names, goals) <- checkStatement context stmt
            pure (updated, accumulatedNames ++ names, accumulatedGoals ++ goals)

{- | checks one statement, claiming its global names before elaboration.
returns its updated context and goals or the first type diagnostic.
-}
checkStatement :: Context -> Statement -> Either TypeDiagnostic (Context, [Identifier], [Goal])
checkStatement context = checkStatementResolved context . resolveStatement

{- | checks a statement that has already crossed the source-resolution boundary.
global declarations keep their source names while local binders use typed ids.
-}
checkStatementResolved :: Context -> Statement -> Either TypeDiagnostic (Context, [Identifier], [Goal])
checkStatementResolved context statement = case statement of
    _ | hasDerivingClause statement -> checkStatements context [statement]
    DataDeclaration name params universe constructors _ -> do
        claimedContext <- claimGlobalNames (name : map fst constructors) context
        withNames (name : map fst constructors) (checkDataDeclaration claimedContext name params universe constructors)
    RecordDeclaration name params universe fields constructor _ -> do
        let conName = fromMaybe (Identifier ("mk" <> unIdentifier name)) constructor
        claimedContext <- claimGlobalNames [name, conName] context
        withNames (name : map recordFieldName fields) (checkRecordDeclaration claimedContext Explicit name params universe fields constructor)
    TypeAlias name params body -> do
        claimedContext <- claimGlobalNames [name] context
        withNames [name] (checkTypeAlias claimedContext name params body)
    Definition partial name maybeType body -> do
        claimedContext <- claimGlobalNames [name] context
        withDefinitionName name (checkDefinition partial claimedContext name maybeType body)
    FunctionDefinition partial name maybeType clauses -> do
        claimedContext <- claimGlobalNames [name] context
        withDefinitionName name (checkFunctionDefinition partial claimedContext name maybeType clauses)
    ClassDeclaration name superclasses params _ fields methods -> do
        let conName = Identifier ("mk" <> unIdentifier name)
            allNames = name : conName : map recordFieldName fields
        claimedContext <- claimGlobalNames allNames context
        withNames [name] $ do
            updated <- checkClassDeclaration claimedContext name superclasses params fields
            let (_, rename) = separateTelescope [(visibility, parameter, fromMaybe (Universe TypeLevel) kind) | (visibility, parameter, kind) <- params]
                defaults =
                    [ (method, rename (compileClauses (definedAsTrue claimedContext) Nothing clauses))
                    | (method, clauses) <- methods
                    , not (null clauses)
                    ]
            _ <- checkClassDefaults updated name defaults
            pure
                updated
                    { contextClassDefaults = Map.insert name defaults (contextClassDefaults updated)
                    }
    InstanceDeclaration className _params headType methods ->
        withNames [className] (checkInstanceDeclaration context className headType methods)
    Evaluation expression -> do
        (_, _, goals) <- synthesize context expression
        pure (context, [], goals)
    FunctionClause{} -> checkStatements context [statement]
    FixityDeclaration associativity precedence operators ->
        let updated = context{contextFixities = foldr (\operator -> Map.insert operator (Fixity associativity precedence)) (contextFixities context) operators}
         in Right (updated, [], [])
    _ -> Right (context, statementNames statement, [])
  where
    -- \| pairs a successful context with names introduced by the statement.
    withNames names result = do
        updated <- result
        pure (updated, names, [])
    -- \| pairs a successful context with one definition name and its goals.
    withDefinitionName name result = do
        (updated, _, goals) <- result
        pure (updated, [name], goals)

{- | collects every global identity introduced by one statement group.
generated constructors and projection names share the declaration claim boundary.
-}
groupNames :: StatementGroup -> [Identifier]
groupNames group = case group of
    DataGroup decls ->
        concat [name : map fst constructors | (name, _, _, constructors) <- decls]
    DefinitionGroup items ->
        [name | (_, name, _, _) <- items]
    SingleStatement statement -> case statement of
        DataDeclaration name _ _ constructors _ ->
            name : map fst constructors
        RecordDeclaration name _ _ _ constructor _ ->
            let conName = fromMaybe (Identifier ("mk" <> unIdentifier name)) constructor
             in [name, conName]
        TypeAlias name _ _ -> [name]
        ClassDeclaration name _ _ _ fields _ ->
            let conName = Identifier ("mk" <> unIdentifier name)
             in name : conName : map recordFieldName fields
        TypeSignature name _ -> [name]
        Definition _ name _ _ -> [name]
        FunctionDefinition _ name _ _ -> [name]
        FunctionClause (Clause name _ _ _) -> [name]
        _ -> []

-- | returns names introduced by statements that do not need elaboration.
statementNames :: Statement -> [Identifier]
statementNames statement = case statement of
    FunctionClause (Clause name _ _ _) -> [name]
    _ -> []
