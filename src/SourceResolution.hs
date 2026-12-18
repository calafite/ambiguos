{-# LANGUAGE OverloadedStrings #-}

{-
author: Walter Linhares
created: 2026-12-18
modified: 2026-12-18
-}

module SourceResolution (
    resolveExpression,
    resolveExpressionIn,
    resolveExpressionPair,
    resolveExpressionPairIn,
    resolveStatement,
    resolveStatements,
) where

import AST (
    CaseBranch (..),
    Clause (..),
    Expression (..),
    Guard (..),
    GuardedRhs (..),
    Identifier,
    LocalId (..),
    Pattern (..),
    RecordField (..),
    Statement (..),
    Visibility (..),
    identifierLocalId,
    isSourceIdentifier,
    localIdentifier,
    unIdentifier,
 )
import Control.Monad.State.Strict (State, evalState, get, put)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Maybe (maybeToList)
import Data.Set (Set)
import qualified Data.Set as Set
import Data.Text (Text)

{- | resolves expression binders to local identities without changing spelling.
lexical maps are used only to translate source references at this boundary;
subsequent equality and lookup use typed local identities.
-}
resolveExpression :: Expression -> Expression
resolveExpression = resolveExpressionIn []

{- | resolves an expression against the current local telescope.
the nearest local with a given spelling seeds name translation at ingress.
-}
resolveExpressionIn :: [Identifier] -> Expression -> Expression
resolveExpressionIn locals expression =
    evalState (resolveIn scope expression) (max (maximumLocalId expression) (maximumIdentifierId locals) + 1)
  where
    scope = Map.fromList [(unIdentifier name, name) | name <- reverse locals]

{- | resolves a type and term with one id supply but independent scopes.
separate root scopes prevent one expression's binder from capturing the other.
-}
resolveExpressionPair :: Expression -> Expression -> (Expression, Expression)
resolveExpressionPair = resolveExpressionPairIn []

{- | resolves a type and term with one id supply and a shared outer telescope.
each expression gets an independent root scope before allocating its binders.
-}
resolveExpressionPairIn :: [Identifier] -> Expression -> Expression -> (Expression, Expression)
resolveExpressionPairIn locals expected source =
    evalState
        ((,) <$> resolveIn scope expected <*> resolveIn scope source)
        (maximum [maximumLocalId expected, maximumLocalId source, maximumIdentifierId locals] + 1)
  where
    scope = Map.fromList [(unIdentifier name, name) | name <- reverse locals]

{- | resolves local binders in a top-level statement batch.
global declaration names remain source identifiers; binder ids are shared
across the batch so generated and parsed declarations use one allocation.
-}
resolveStatements :: [Statement] -> [Statement]
resolveStatements statements =
    evalState resolveBatch (maximumStatementId statements + 1)
  where
    sourceSignatures =
        Map.fromList [(name, signature) | TypeSignature name signature <- statements]
    resolveBatch = do
        resolvedSignatures <- traverse (resolveIn Map.empty) sourceSignatures
        traverse (resolveTopLevelStatementWith resolvedSignatures) statements

-- | resolves one source statement through the same top-level boundary.
resolveStatement :: Statement -> Statement
resolveStatement statement =
    evalState (resolveTopLevelStatement statement) (maximumStatementId [statement] + 1)

type Scope = Map Text Identifier

type Resolver = State Integer

{- | resolves names under the lexical scope and allocates identities for binders.
scope updates are immutable, so nested shadowing cannot rewrite an outer id.
-}
resolveIn :: Scope -> Expression -> Resolver Expression
resolveIn scope expression = case expression of
    Variable name -> pure (Variable (resolveName scope name))
    Lambda visibility binder maybeType body -> do
        resolvedType <- traverse (resolveIn scope) maybeType
        (resolvedBinder, bodyScope) <- resolveBinder scope binder
        resolvedBody <- resolveIn bodyScope body
        pure (Lambda visibility resolvedBinder resolvedType resolvedBody)
    Pi visibility binder domain codomain -> do
        resolvedDomain <- resolveIn scope domain
        (resolvedBinder, bodyScope) <- resolveBinder scope binder
        resolvedCodomain <- resolveIn bodyScope codomain
        pure (Pi visibility resolvedBinder resolvedDomain resolvedCodomain)
    Let binder maybeType definition body -> do
        resolvedType <- traverse (resolveIn scope) maybeType
        resolvedDefinition <- resolveIn scope definition
        (resolvedBinder, bodyScope) <- resolveBinder scope binder
        resolvedBody <- resolveIn bodyScope body
        pure (Let resolvedBinder resolvedType resolvedDefinition resolvedBody)
    Application visibility function argument ->
        Application visibility <$> resolveIn scope function <*> resolveIn scope argument
    Annotation term annotationType ->
        Annotation <$> resolveIn scope term <*> resolveIn scope annotationType
    ByRun term -> ByRun <$> resolveIn scope term
    Located sourceSpan term -> Located sourceSpan <$> resolveIn scope term
    Projection term field -> do
        resolvedTerm <- resolveIn scope term
        pure (Projection resolvedTerm field)
    RecordLiteral record fields -> do
        resolvedFields <- traverse resolveField fields
        pure (RecordLiteral (resolveName scope record) resolvedFields)
    Tuple elements -> Tuple <$> traverse (resolveIn scope) elements
    Case target motive branches -> do
        resolvedTarget <- resolveIn scope target
        resolvedMotive <- traverse resolveMotive motive
        resolvedBranches <- traverse (resolveBranch scope) branches
        pure (Case resolvedTarget resolvedMotive resolvedBranches)
    _ -> pure expression
  where
    -- \| resolves a record value while preserving its field label.
    resolveField (field, value) = do
        resolvedValue <- resolveIn scope value
        pure (field, resolvedValue)
    -- \| resolves a motive body under its newly allocated binder.
    resolveMotive (binder, motiveType) = do
        (resolvedBinder, motiveScope) <- resolveBinder scope binder
        resolvedType <- resolveIn motiveScope motiveType
        pure (resolvedBinder, resolvedType)

{- | resolves a source variable through the nearest lexical binding.
resolved names bypass spelling lookup so identity never depends on display.
-}
resolveName :: Scope -> Identifier -> Identifier
resolveName scope name
    | not (isSourceIdentifier name) = name
    | otherwise = Map.findWithDefault name (unIdentifier name) scope

{- | allocates or preserves a binder id and returns its extended scope.
an existing local id is retained; a source binder receives the next id.
-}
resolveBinder :: Scope -> Identifier -> Resolver (Identifier, Scope)
resolveBinder scope binder = do
    resolvedBinder <- case identifierLocalId binder of
        Just _ -> pure binder
        Nothing -> do
            nextId <- get
            put (nextId + 1)
            pure (localIdentifier (LocalId nextId) binder)
    let extendedScope = Map.insert (unIdentifier binder) resolvedBinder scope
    pure (resolvedBinder, extendedScope)

{- | resolves pattern binders and all expressions scoped by one case branch.
each branch starts from the same outer scope and receives fresh local ids.
-}
resolveBranch :: Scope -> CaseBranch -> Resolver CaseBranch
resolveBranch scope (CaseBranch pattern rhss statements) = do
    (resolvedPattern, patternScope, _) <- resolvePattern scope Set.empty pattern
    (resolvedStatements, statementScope) <- resolveLocalStatements patternScope statements
    resolvedRhss <- traverse (resolveRhs statementScope) rhss
    pure (CaseBranch resolvedPattern resolvedRhss resolvedStatements)

-- | resolves variables in guards and the body under prior pattern guards.
resolveRhs :: Scope -> GuardedRhs -> Resolver GuardedRhs
resolveRhs scope (GuardedRhs guards body) = do
    (resolvedGuards, bodyScope) <- resolveGuards scope guards
    resolvedBody <- resolveIn bodyScope body
    pure (GuardedRhs resolvedGuards resolvedBody)

-- | resolves each guard before extending scope with its pattern binders.
resolveGuards :: Scope -> [Guard] -> Resolver ([Guard], Scope)
resolveGuards scope [] = pure ([], scope)
resolveGuards scope (guard : remaining) = case guard of
    BoolGuard condition -> do
        resolvedCondition <- resolveIn scope condition
        (resolvedRemaining, finalScope) <- resolveGuards scope remaining
        pure (BoolGuard resolvedCondition : resolvedRemaining, finalScope)
    PatGuard pattern condition -> do
        resolvedCondition <- resolveIn scope condition
        (resolvedPattern, patternScope, _) <- resolvePattern scope Set.empty pattern
        (resolvedRemaining, finalScope) <- resolveGuards patternScope remaining
        pure (PatGuard resolvedPattern resolvedCondition : resolvedRemaining, finalScope)

{- | resolves pattern variables while retaining repeated names in one pattern.
repeated source names reuse the first id so linearity checks still detect them.
-}
resolvePattern :: Scope -> Set Text -> Pattern -> Resolver (Pattern, Scope, Set Text)
resolvePattern scope boundNames pattern = case pattern of
    PatVar name -> do
        (resolvedName, extendedScope, extendedNames) <- bindPatternName scope boundNames name
        pure (PatVar resolvedName, extendedScope, extendedNames)
    PatAs name inner -> do
        (resolvedName, nameScope, extendedNames) <- bindPatternName scope boundNames name
        (resolvedInner, innerScope, finalNames) <- resolvePattern nameScope extendedNames inner
        pure (PatAs resolvedName resolvedInner, innerScope, finalNames)
    PatCon constructor arguments -> do
        (resolvedArguments, extendedScope, extendedNames) <- resolvePatterns scope boundNames arguments
        pure (PatCon constructor resolvedArguments, extendedScope, extendedNames)
    PatTuple elements -> do
        (resolvedElements, extendedScope, extendedNames) <- resolvePatterns scope boundNames elements
        pure (PatTuple resolvedElements, extendedScope, extendedNames)
    PatList elements -> do
        (resolvedElements, extendedScope, extendedNames) <- resolvePatterns scope boundNames elements
        pure (PatList resolvedElements, extendedScope, extendedNames)
    _ -> pure (pattern, scope, boundNames)

-- | resolves pattern elements from left to right under accumulated bindings.
resolvePatterns :: Scope -> Set Text -> [Pattern] -> Resolver ([Pattern], Scope, Set Text)
resolvePatterns scope boundNames [] = pure ([], scope, boundNames)
resolvePatterns scope boundNames (pattern : remaining) = do
    (resolvedPattern, patternScope, extendedNames) <- resolvePattern scope boundNames pattern
    (resolvedRemaining, finalScope, finalNames) <- resolvePatterns patternScope extendedNames remaining
    pure (resolvedPattern : resolvedRemaining, finalScope, finalNames)

-- | gives each new pattern variable a distinct id unless it repeats locally.
bindPatternName :: Scope -> Set Text -> Identifier -> Resolver (Identifier, Scope, Set Text)
bindPatternName scope boundNames name = case identifierLocalId name of
    Just _ ->
        pure (name, Map.insert (unIdentifier name) name scope, Set.insert (unIdentifier name) boundNames)
    Nothing
        | Set.member spelling boundNames ->
            let resolvedName = Map.findWithDefault name spelling scope
             in pure (resolvedName, scope, boundNames)
        | otherwise -> do
            (resolvedName, extendedScope) <- resolveBinder scope name
            pure (resolvedName, extendedScope, Set.insert spelling boundNames)
  where
    spelling = unIdentifier name

{- | resolves mutually visible local declarations before their use sites.
all names are allocated first so recursive definitions share stable ids.
-}
resolveLocalStatements :: Scope -> [Statement] -> Resolver ([Statement], Scope)
resolveLocalStatements scope statements = do
    (extendedScope, _) <- allocateStatementNames scope Map.empty (concatMap localStatementNames statements)
    resolvedStatements <- traverse (resolveLocalStatement extendedScope) statements
    pure (resolvedStatements, extendedScope)

-- | allocates one identity per distinct local declaration spelling.
allocateStatementNames :: Scope -> Map Text Identifier -> [Identifier] -> Resolver (Scope, Map Text Identifier)
allocateStatementNames scope allocated [] = pure (scope, allocated)
allocateStatementNames scope allocated (name : remaining) =
    case Map.lookup spelling allocated of
        Just _ -> allocateStatementNames scope allocated remaining
        Nothing -> do
            (resolvedName, extendedScope) <- resolveBinder scope name
            allocateStatementNames extendedScope (Map.insert spelling resolvedName allocated) remaining
  where
    spelling = unIdentifier name

-- | returns names introduced by local definitions and function clauses.
localStatementNames :: Statement -> [Identifier]
localStatementNames statement = case statement of
    Definition _ name _ _ -> [name]
    FunctionDefinition _ name _ _ -> [name]
    FunctionClause (Clause name _ _ _) -> [name]
    _ -> []

-- | resolves a local statement under its recursive declaration scope.
resolveLocalStatement :: Scope -> Statement -> Resolver Statement
resolveLocalStatement scope statement = case statement of
    TypeSignature name annotationType ->
        TypeSignature (resolveName scope name) <$> resolveIn scope annotationType
    Definition partial name maybeType body -> do
        resolvedType <- traverse (resolveIn scope) maybeType
        let bodyScope = implicitSignatureScope scope resolvedType
        resolvedBody <- resolveIn bodyScope body
        pure (Definition partial (resolveName scope name) resolvedType resolvedBody)
    FunctionDefinition partial name maybeType clauses -> do
        resolvedType <- traverse (resolveIn scope) maybeType
        let clauseScope = implicitSignatureScope scope resolvedType
        resolvedClauses <- traverse (resolveClause clauseScope) clauses
        pure (FunctionDefinition partial (resolveName scope name) resolvedType resolvedClauses)
    FunctionClause clause -> FunctionClause <$> resolveClause scope clause
    Evaluation expression -> Evaluation <$> resolveIn scope expression
    _ -> pure statement

-- | resolves clause patterns, guards, bodies, and recursive local declarations.
resolveClause :: Scope -> Clause -> Resolver Clause
resolveClause = resolveClauseWith True

-- | resolves a global function clause without treating its name as local.
resolveGlobalClause :: Scope -> Clause -> Resolver Clause
resolveGlobalClause = resolveClauseWith False

-- | resolves a clause while choosing whether its function name is local.
resolveClauseWith :: Bool -> Scope -> Clause -> Resolver Clause
resolveClauseWith resolveNameLocally scope (Clause name patterns rhss statements) = do
    (resolvedPatterns, patternScope, _) <- resolvePatterns scope Set.empty patterns
    (resolvedStatements, statementScope) <- resolveLocalStatements patternScope statements
    resolvedRhss <- traverse (resolveRhs statementScope) rhss
    let resolvedName = if resolveNameLocally then resolveName scope name else name
    pure (Clause resolvedName resolvedPatterns resolvedRhss resolvedStatements)

-- | resolves one top-level statement while preserving its global name.
resolveTopLevelStatement :: Statement -> Resolver Statement
resolveTopLevelStatement = resolveTopLevelStatementWith Map.empty

{- | resolves a declaration using any separately declared function signature.
the resolved signature supplies the implicit binders visible in clause bodies.
-}
resolveTopLevelStatementWith :: Map Identifier Expression -> Statement -> Resolver Statement
resolveTopLevelStatementWith signatures statement = case statement of
    TypeSignature name annotationType ->
        TypeSignature name <$> maybe (resolveIn Map.empty annotationType) pure (Map.lookup name signatures)
    Definition partial name maybeType body -> do
        resolvedType <- traverse (resolveIn Map.empty) maybeType
        let bodyType = case resolvedType of
                Just signature -> Just signature
                Nothing -> Map.lookup name signatures
            bodyScope = implicitSignatureScope Map.empty bodyType
        resolvedBody <- resolveIn bodyScope body
        pure (Definition partial name resolvedType resolvedBody)
    FunctionClause clause -> do
        let clauseScope = implicitSignatureScope Map.empty (Map.lookup (clauseName clause) signatures)
        FunctionClause <$> resolveGlobalClause clauseScope clause
    FunctionDefinition partial name maybeType clauses -> do
        resolvedType <- traverse (resolveIn Map.empty) maybeType
        let clauseType = case resolvedType of
                Just signature -> Just signature
                Nothing -> Map.lookup name signatures
            clauseScope = implicitSignatureScope Map.empty clauseType
        resolvedClauses <- traverse (resolveGlobalClause clauseScope) clauses
        pure (FunctionDefinition partial name resolvedType resolvedClauses)
    Evaluation expression -> Evaluation <$> resolveIn Map.empty expression
    DataDeclaration name params universe constructors derivingClasses -> do
        (resolvedParams, parameterScope) <- resolveParams Map.empty params
        resolvedUniverse <- resolveIn parameterScope universe
        resolvedConstructors <- traverse (resolveConstructor parameterScope) constructors
        pure (DataDeclaration name resolvedParams resolvedUniverse resolvedConstructors derivingClasses)
    TypeAlias name params body -> do
        (resolvedParams, parameterScope) <- resolveParams Map.empty params
        resolvedBody <- resolveIn parameterScope body
        pure (TypeAlias name resolvedParams resolvedBody)
    RecordDeclaration name params universe fields constructor derivingClasses -> do
        (resolvedParams, parameterScope) <- resolveParams Map.empty params
        resolvedUniverse <- resolveIn parameterScope universe
        resolvedFields <- traverse (resolveField parameterScope) fields
        pure (RecordDeclaration name resolvedParams resolvedUniverse resolvedFields constructor derivingClasses)
    ClassDeclaration name superclasses params universe fields methods -> do
        (resolvedParams, parameterScope) <- resolveClassParams Map.empty params
        resolvedSuperclasses <- traverse (resolveIn parameterScope) superclasses
        resolvedUniverse <- resolveIn parameterScope universe
        resolvedFields <- traverse (resolveField parameterScope) fields
        resolvedMethods <- traverse (resolveMethod parameterScope) methods
        pure (ClassDeclaration name resolvedSuperclasses resolvedParams resolvedUniverse resolvedFields resolvedMethods)
    InstanceDeclaration className params headType methods -> do
        (resolvedParams, parameterScope) <- resolveParams Map.empty params
        resolvedHead <- resolveIn parameterScope headType
        resolvedMethods <- traverse (resolveMethod parameterScope) methods
        pure (InstanceDeclaration className resolvedParams resolvedHead resolvedMethods)
    _ -> pure statement
  where
    -- \| resolves a constructor type under declaration parameters.
    resolveConstructor scope (name, constructorType) = do
        resolvedType <- resolveIn scope constructorType
        pure (name, resolvedType)
    -- \| resolves a field type while preserving its global field name.
    resolveField scope field = do
        resolvedType <- resolveIn scope (recordFieldType field)
        pure field{recordFieldType = resolvedType}
    -- \| resolves method clauses under declaration parameters.
    resolveMethod scope (name, clauses) = do
        resolvedClauses <- traverse (resolveGlobalClause scope) clauses
        pure (name, resolvedClauses)

{- | exposes non-explicit function parameters to a declaration body.
these binders are not named by clause patterns and must keep signature identity.
-}
implicitSignatureScope :: Scope -> Maybe Expression -> Scope
implicitSignatureScope scope Nothing = scope
implicitSignatureScope scope (Just expression) = collect scope expression
  where
    collect current (Located _ inner) = collect current inner
    collect current (Pi visibility binder _ codomain) =
        let bodyScope
                | visibility == Explicit = current
                | otherwise = Map.insert (unIdentifier binder) binder current
         in collect bodyScope codomain
    collect current _ = current

{- | resolves dependent declaration parameters from left to right.
each parameter type sees earlier binders but not its own binder.
-}
resolveParams :: Scope -> [(Visibility, Identifier, Expression)] -> Resolver ([(Visibility, Identifier, Expression)], Scope)
resolveParams scope [] = pure ([], scope)
resolveParams scope ((visibility, name, parameterType) : remaining) = do
    resolvedType <- resolveIn scope parameterType
    (resolvedName, extendedScope) <- resolveBinder scope name
    (resolvedRemaining, finalScope) <- resolveParams extendedScope remaining
    pure ((visibility, resolvedName, resolvedType) : resolvedRemaining, finalScope)

-- | resolves class parameters whose constraint type may be omitted.
resolveClassParams :: Scope -> [(Visibility, Identifier, Maybe Expression)] -> Resolver ([(Visibility, Identifier, Maybe Expression)], Scope)
resolveClassParams scope [] = pure ([], scope)
resolveClassParams scope ((visibility, name, maybeType) : remaining) = do
    resolvedType <- traverse (resolveIn scope) maybeType
    (resolvedName, extendedScope) <- resolveBinder scope name
    (resolvedRemaining, finalScope) <- resolveClassParams extendedScope remaining
    pure ((visibility, resolvedName, resolvedType) : resolvedRemaining, finalScope)

-- | finds all existing local ids in a statement batch.
maximumStatementId :: [Statement] -> Integer
maximumStatementId statements =
    maximum (-1 : [value | Just (LocalId value) <- map identifierLocalId (concatMap statementIdentifiers statements)])

{- | finds the highest local id already present in an expression.
starting above it prevents a repeated pass from colliding with prior ids.
-}
maximumLocalId :: Expression -> Integer
maximumLocalId expression =
    maximum (-1 : [value | Just (LocalId value) <- map identifierLocalId (expressionIdentifiers expression)])

-- | finds the largest local id in a telescope to keep future ids distinct.
maximumIdentifierId :: [Identifier] -> Integer
maximumIdentifierId names =
    maximum (-1 : [value | Just (LocalId value) <- map identifierLocalId names])

{- | collects identifiers from an expression and its nested syntax.
the traversal includes binders and hidden branches so allocation avoids ids
even when a later phase leaves those forms untouched.
-}
expressionIdentifiers :: Expression -> [Identifier]
expressionIdentifiers expression = case expression of
    Variable name -> [name]
    Lambda _ binder maybeType body -> binder : maybe [] expressionIdentifiers maybeType ++ expressionIdentifiers body
    Pi _ binder domain codomain -> binder : expressionIdentifiers domain ++ expressionIdentifiers codomain
    Let binder maybeType definition body -> binder : maybe [] expressionIdentifiers maybeType ++ expressionIdentifiers definition ++ expressionIdentifiers body
    Application _ function argument -> expressionIdentifiers function ++ expressionIdentifiers argument
    Annotation term annotationType -> expressionIdentifiers term ++ expressionIdentifiers annotationType
    ByRun term -> expressionIdentifiers term
    Located _ term -> expressionIdentifiers term
    Projection term field -> field : expressionIdentifiers term
    RecordLiteral record fields -> record : concat [field : expressionIdentifiers value | (field, value) <- fields]
    Tuple elements -> concatMap expressionIdentifiers elements
    Case target motive branches ->
        expressionIdentifiers target
            ++ maybe [] (\(binder, motiveType) -> binder : expressionIdentifiers motiveType) motive
            ++ concatMap branchIdentifiers branches
    Hole name -> maybeToList name
    _ -> []

-- | collects names in a branch, including nested local declarations.
branchIdentifiers :: CaseBranch -> [Identifier]
branchIdentifiers (CaseBranch pattern rhss statements) =
    patternIdentifiers pattern ++ concatMap rhsIdentifiers rhss ++ concatMap statementIdentifiers statements

-- | collects names from a pattern without assigning them identities.
patternIdentifiers :: Pattern -> [Identifier]
patternIdentifiers pattern = case pattern of
    PatVar name -> [name]
    PatAs name inner -> name : patternIdentifiers inner
    PatCon constructor arguments -> constructor : concatMap patternIdentifiers arguments
    PatTuple elements -> concatMap patternIdentifiers elements
    PatList elements -> concatMap patternIdentifiers elements
    _ -> []

-- | collects names from guards and the guarded body.
rhsIdentifiers :: GuardedRhs -> [Identifier]
rhsIdentifiers (GuardedRhs guards body) = concatMap guardIdentifiers guards ++ expressionIdentifiers body

-- | collects names from one guard.
guardIdentifiers :: Guard -> [Identifier]
guardIdentifiers guard = case guard of
    BoolGuard condition -> expressionIdentifiers condition
    PatGuard pattern condition -> patternIdentifiers pattern ++ expressionIdentifiers condition

-- | collects names from statements nested in a branch.
statementIdentifiers :: Statement -> [Identifier]
statementIdentifiers statement = case statement of
    TypeSignature name annotationType -> name : expressionIdentifiers annotationType
    Definition _ name maybeType body -> name : maybe [] expressionIdentifiers maybeType ++ expressionIdentifiers body
    FunctionClause clause -> clauseIdentifiers clause
    FunctionDefinition _ name maybeType clauses -> name : maybe [] expressionIdentifiers maybeType ++ concatMap clauseIdentifiers clauses
    Evaluation expression -> expressionIdentifiers expression
    DataDeclaration name params universe constructors _ ->
        name
            : concat [[binder] ++ expressionIdentifiers ty | (_, binder, ty) <- params]
            ++ expressionIdentifiers universe
            ++ concat [[constructor] ++ expressionIdentifiers ty | (constructor, ty) <- constructors]
    TypeAlias name params body ->
        name : concat [[binder] ++ expressionIdentifiers ty | (_, binder, ty) <- params] ++ expressionIdentifiers body
    RecordDeclaration name params universe fields constructor _ ->
        name
            : concat [[binder] ++ expressionIdentifiers ty | (_, binder, ty) <- params]
            ++ expressionIdentifiers universe
            ++ concat [[recordFieldName field] ++ expressionIdentifiers (recordFieldType field) | field <- fields]
            ++ maybeToList constructor
    ClassDeclaration name superclasses params universe fields methods ->
        name
            : concatMap expressionIdentifiers superclasses
            ++ concat [[binder] ++ maybe [] expressionIdentifiers constraint | (_, binder, constraint) <- params]
            ++ expressionIdentifiers universe
            ++ concat [[recordFieldName field] ++ expressionIdentifiers (recordFieldType field) | field <- fields]
            ++ concat [[method] ++ concatMap clauseIdentifiers clauses | (method, clauses) <- methods]
    InstanceDeclaration className params headType methods ->
        className
            : concat [[binder] ++ expressionIdentifiers ty | (_, binder, ty) <- params]
            ++ expressionIdentifiers headType
            ++ concat [[method] ++ concatMap clauseIdentifiers clauses | (method, clauses) <- methods]
    _ -> []

-- | collects names from a function clause and its local declarations.
clauseIdentifiers :: Clause -> [Identifier]
clauseIdentifiers (Clause name patterns rhss statements) =
    name : concatMap patternIdentifiers patterns ++ concatMap rhsIdentifiers rhss ++ concatMap statementIdentifiers statements
