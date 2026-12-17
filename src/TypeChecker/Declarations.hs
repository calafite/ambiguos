{-# LANGUAGE OverloadedStrings #-}

module TypeChecker.Declarations
    ( checkStatement
    , checkStatements
    , instancesOverlap
    , statementNames
    , synthesize
    ) where

import AST (Clause (..), Fixity (..), Identifier (..), RecordField (..), Statement (..), Visibility (..))
import Control.Monad (foldM)
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe)
import qualified Data.Set as Set
import Evaluation (Value (..))
import PatternMatch (compileClauses)
import TypeChecker.Declarations.Data (checkDataDeclaration, checkMutualDataDeclarations)
import TypeChecker.Declarations.Definition
    ( checkDefinition
    , checkFunctionDefinition
    , checkMutualDefinitions
    , checkTypeAlias
    , synthesize
    )
import TypeChecker.Declarations.Record (checkClassDeclaration, checkInstanceDeclaration, checkRecordDeclaration, instancesOverlap)
import TypeChecker.Deriving (expandDeriving, hasDerivingClause)
import TypeChecker.Mutual (StatementGroup (..), groupMutualStatements)
import TypeChecker.Types (Context (..), DataInfo (..), Goal, TypeDiagnostic, TypeError (..), plainDiagnostic)

checkStatements :: Context -> [Statement] -> Either TypeDiagnostic (Context, [Identifier], [Goal])
checkStatements initialCtx statements = do
    expanded <- expandDeriving statements
    foldM step (initialCtx, [], []) (groupMutualStatements expanded)
  where
    step (ctx, accNames, accGoals) group = do
        let (dataOrConNames, allNames) = groupNames group
        claimed <- claimNames dataOrConNames allNames ctx
        checkGroup (claimed, accNames, accGoals) group
    checkGroup (ctx, accNames, accGoals) group = case group of
        DataGroup [(name, params, univ, constructors)] -> do
            updated <- checkDataDeclaration ctx name params univ constructors
            pure (updated, accNames ++ (name : map fst constructors), accGoals)
        DataGroup decls -> do
            updated <- checkMutualDataDeclarations ctx decls
            let names = concat [name : map fst constructors | (name, _, _, constructors) <- decls]
            pure (updated, accNames ++ names, accGoals)
        DefinitionGroup [(isPartial, name, maybeType, Left body)] -> do
            (updated, _, goals) <- checkDefinition isPartial ctx name maybeType body
            pure (updated, accNames ++ [name], accGoals ++ goals)
        DefinitionGroup [(isPartial, name, maybeType, Right clauses)] -> do
            (updated, _, goals) <- checkFunctionDefinition isPartial ctx name maybeType clauses
            pure (updated, accNames ++ [name], accGoals ++ goals)
        DefinitionGroup items -> do
            (updated, names, goals) <- checkMutualDefinitions ctx items
            pure (updated, accNames ++ names, accGoals ++ goals)
        SingleStatement stmt -> do
            (updated, names, goals) <- checkStatement ctx stmt
            pure (updated, accNames ++ names, accGoals ++ goals)

checkStatement :: Context -> Statement -> Either TypeDiagnostic (Context, [Identifier], [Goal])
checkStatement context statement = case statement of
    _ | hasDerivingClause statement -> checkStatements context [statement]
    DataDeclaration name params universe constructors _ -> do
        ctx <- claimNames (name : map fst constructors) (name : map fst constructors) context
        withNames (name : map fst constructors) (checkDataDeclaration ctx name params universe constructors)
    RecordDeclaration name params universe fields constructor _ -> do
        let conName = fromMaybe (Identifier ("mk" <> unIdentifier name)) constructor
            allNames = name : conName : map recordFieldName fields
        ctx <- claimNames [name, conName] allNames context
        withNames (name : map recordFieldName fields) (checkRecordDeclaration ctx Explicit name params universe fields constructor)
    TypeAlias name params body -> do
        ctx <- claimNames [] [name] context
        withNames [name] (checkTypeAlias ctx name params body)
    Definition partial name maybeType body -> do
        ctx <- claimNames [] [name] context
        withDefinitionName name (checkDefinition partial ctx name maybeType body)
    FunctionDefinition partial name maybeType clauses -> do
        ctx <- claimNames [] [name] context
        withDefinitionName name (checkFunctionDefinition partial ctx name maybeType clauses)
    ClassDeclaration name superclasses params _ fields methods -> do
        let conName = Identifier ("mk" <> unIdentifier name)
            allNames = name : conName : map recordFieldName fields
        ctx <- claimNames [name, conName] allNames context
        withNames [name] $ do
            updated <- checkClassDeclaration ctx name superclasses params fields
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


-- | Names a statement group (re)defines at top level: @(dataOrConNames, allNames)@.
groupNames :: StatementGroup -> ([Identifier], [Identifier])
groupNames group = case group of
    DataGroup decls ->
        let names = concat [name : map fst constructors | (name, _, _, constructors) <- decls]
         in (names, names)
    DefinitionGroup items ->
        let names = [name | (_, name, _, _) <- items]
         in ([], names)
    SingleStatement statement -> case statement of
        DataDeclaration name _ _ constructors _ ->
            let names = name : map fst constructors
             in (names, names)
        RecordDeclaration name _ _ fields constructor _ ->
            let conName = fromMaybe (Identifier ("mk" <> unIdentifier name)) constructor
             in ([name, conName], name : conName : map recordFieldName fields)
        TypeAlias name _ _ -> ([], [name])
        ClassDeclaration name _ _ _ fields _ ->
            let conName = Identifier ("mk" <> unIdentifier name)
             in ([name, conName], name : conName : map recordFieldName fields)
        TypeSignature name _ -> ([], [name])
        Definition _ name _ _ -> ([], [name])
        FunctionDefinition _ name _ _ -> ([], [name])
        FunctionClause (Clause name _ _ _) -> ([], [name])
        _ -> ([], [])

-- | A top-level definition takes over a name that was only backing an
-- imported entity ('contextHidden'), making it visible. Definitions
-- (functions and values) may do so: qualified names keep the imported
-- definition's own type and value, and the alias entry pointing to the
-- claimed name is removed so qualified references keep their own entry.
-- Data types, constructors and postulates are identified by name during
-- evaluation, so redefining one that a qualified name still denotes would
-- silently conflate the two; that is reported as a clash. Redefining any
-- already-declared data type or constructor is rejected.
claimNames :: [Identifier] -> [Identifier] -> Context -> Either TypeDiagnostic Context
claimNames dataOrConNames names ctx =
    case [(name, aliasesOf name) | name <- claimed, name `elem` dataOrConNames || identifiedByName name, not (null (aliasesOf name))] of
        (name, qualifiedNames) : _ -> Left (plainDiagnostic (QualifiedImportClash name qualifiedNames))
        [] -> case [name | name <- names, Set.member name dataNames || Set.member name constructorNames] of
            name : _
                | name == Identifier "Void" -> Left (plainDiagnostic (ReservedDataTypeName name))
                | otherwise -> Left (plainDiagnostic (CannotRedefineName name))
            [] ->
                Right
                    ctx
                        { contextHidden = foldr Set.delete (contextHidden ctx) claimed
                        , contextAliases = Map.filter (`notElem` claimed) (contextAliases ctx)
                        }
  where
    claimed = filter (`Set.member` contextHidden ctx) names
    aliasesOf name = [alias | (alias, target) <- Map.toList (contextAliases ctx), target == name]
    dataNames = Map.keysSet (contextData ctx)
    constructorNames =
        Set.fromList
            [ constructor
            | info <- Map.elems (contextData ctx)
            , (constructor, _) <- dataConstructors info
            ]
    identifiedByName name =
        Set.member name dataNames
            || Set.member name constructorNames
            || case Map.lookup name (contextEnv ctx) of
                Nothing -> True
                Just (VCon _ _) -> True
                Just _ -> False

statementNames :: Statement -> [Identifier]
statementNames statement = case statement of
    FunctionClause (Clause name _ _ _) -> [name]
    _ -> []
