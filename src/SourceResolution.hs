{-# LANGUAGE OverloadedStrings #-}

{-
author: Walter Linhares
created: 2026-12-18
modified: 2026-12-24
-}

{- | gives every bound variable a number of its own.

a variable is known by its number and the spelling is only for display, so two variables must never
share one while both can be seen. the numbers come from three ranges that never meet. the binders of
a source text get even numbers here. the binders that the elaborator adds get odd numbers from a
supply that only grows (typechecker.types). everything else gets negative numbers: a binder that pure
code renames, one that evaluation makes, and every binder of an expression that a context stores. a
local variable of an elaboration is therefore even or odd, and no binder of a stored type, of an
unfolded definition or of a renamed term can capture it.
-}
module SourceResolution (
    resolveExpression,
    resolveExpressionIn,
    resolveExpressionPair,
    resolveExpressionPairIn,
    resolveStatement,
    resolveStatements,
    separateBinders,
    separateTelescope,
    renameBranchBinders,
    expressionIdentifiers,
) where

import AST (
    CaseBranch (..),
    Clause (..),
    Expression (..),
    Guard (..),
    GuardedRhs (..),
    Identifier (..),
    LocalId (..),
    Pattern (..),
    RecordField (..),
    Statement (..),
    Visibility (..),
    identifierLocalId,
    localIdentifier,
    unIdentifier,
 )
import Control.Monad.State.Strict (State, evalState, get, put)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Maybe (maybeToList)

{- | gives the binders of a generated expression that have no number a negative one.
the expression is made by the checker and not read from a source text, so its numbers must not be
even. binders that have a number keep it.
-}
resolveExpression :: Expression -> Expression
resolveExpression expression = evalState (resolveIn Map.empty expression) (generatedNumbers (expressionIdentifiers expression))

{- | gives every binder of an expression a new negative number, which is what a context stores.
free variables stay as they are, and no two binders get the same number. the expression must have no
unsolved metavariable: a solution may mention a variable that a binder around the metavariable binds,
and renaming that binder would cut the two apart.
-}
separateBinders :: Expression -> Expression
separateBinders = separateIn Map.empty []

{- | gives the parameters of a declaration new negative numbers, with the function that renames them in what they bind.
the function also renames every binder of the expression it is given.
-}
separateTelescope :: [(visibility, Identifier, Expression)] -> ([(visibility, Identifier, Expression)], Expression -> Expression)
separateTelescope parameters = (zipWith3 renameParameter scopes fresh parameters, separateIn (Map.fromList bindings) fresh)
  where
    names = [name | (_, name, _) <- parameters]
    highest = lowestNumber (names ++ concat [expressionIdentifiers domain | (_, _, domain) <- parameters])
    fresh = [localIdentifier (LocalId (highest - position)) name | (position, name) <- zip [1 ..] names]
    bindings = zip names fresh
    scopes = [Map.fromList (take position bindings) | position <- [0 .. length bindings]]
    renameParameter scope new (visibility, _, domain) = (visibility, new, separateIn scope fresh domain)

{- | renames binders of a branch, with all their uses, to the names given for them.
no other binder changes. the new names must not occur in the branch.
-}
renameBranchBinders :: Map Identifier Identifier -> CaseBranch -> CaseBranch
renameBranchBinders chosen branch = evalState (resolveBranch Map.empty branch) numbers{chosenNames = chosen}
  where
    numbers = generatedNumbers (expressionIdentifiers (Case (Tuple []) Nothing [branch]))

-- | gives every binder a new negative number and renames the free variables of a scope. the numbers given avoid the listed names.
separateIn :: Scope -> [Identifier] -> Expression -> Expression
separateIn scope avoided expression = evalState (resolveIn scope expression) (storedNumbers (expressionIdentifiers expression ++ avoided))

{- | resolves an expression against the current local telescope.
the nearest local with a given spelling seeds name translation at ingress.
-}
resolveExpressionIn :: [Identifier] -> Expression -> Expression
resolveExpressionIn locals expression =
    evalState (resolveIn (scopeOf locals) expression) (sourceNumbers (expressionIdentifiers expression ++ locals))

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
        (sourceNumbers (expressionIdentifiers expected ++ expressionIdentifiers source ++ locals))
  where
    scope = scopeOf locals

-- | the scope in which each local variable is read by its spelling, the innermost first.
scopeOf :: [Identifier] -> Scope
scopeOf locals = Map.fromList [(Identifier (unIdentifier name), name) | name <- reverse locals]

{- | resolves local binders in a top-level statement batch.
global declaration names remain source identifiers; binder ids are shared
across the batch so generated and parsed declarations use one allocation.
-}
resolveStatements :: [Statement] -> [Statement]
resolveStatements statements =
    evalState resolveBatch (sourceNumbers (concatMap statementIdentifiers statements))
  where
    sourceSignatures =
        Map.fromList [(name, signature) | TypeSignature name signature <- statements]
    resolveBatch = do
        resolvedSignatures <- traverse (resolveIn Map.empty) sourceSignatures
        traverse (resolveTopLevelStatementWith resolvedSignatures) statements

-- | resolves one source statement through the same top-level boundary.
resolveStatement :: Statement -> Statement
resolveStatement statement =
    evalState (resolveTopLevelStatement statement) (sourceNumbers (statementIdentifiers statement))

-- | the name that each name in scope stands for.
type Scope = Map Identifier Identifier

-- | the numbers that are still to be given, whether a binder that has a number gets a new one, and the names chosen for some binders.
data Numbers = Numbers
    { nextNumber :: !Integer
    , numberStep :: !Integer
    , renumbersAll :: !Bool
    , chosenNames :: !(Map Identifier Identifier)
    }

type Resolver = State Numbers

-- | the numbers for a source text: even, and above every number that the given names have.
sourceNumbers :: [Identifier] -> Numbers
sourceNumbers names = Numbers (if even highest then highest + 2 else highest + 1) 2 False Map.empty
  where
    highest = maximum (-2 : [value | Just (LocalId value) <- map identifierLocalId names])

-- | the numbers for an expression that the checker makes: negative, and below every number that the given names have.
generatedNumbers :: [Identifier] -> Numbers
generatedNumbers names = Numbers (lowestNumber names - 1) (-1) False Map.empty

-- | the same numbers, given to every binder.
storedNumbers :: [Identifier] -> Numbers
storedNumbers names = (generatedNumbers names){renumbersAll = True}

-- | the lowest number that the given names have, or zero when none is negative.
lowestNumber :: [Identifier] -> Integer
lowestNumber names = minimum (0 : [value | Just (LocalId value) <- map identifierLocalId names])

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

{- | reads a name through the nearest binding of it in scope.
a name that has a number is found by that number, never by its spelling.
-}
resolveName :: Scope -> Identifier -> Identifier
resolveName scope name = Map.findWithDefault name name scope

{- | gives a binder its number and returns the scope with it.
a binder that has a number keeps it, unless every binder is to get a new one or a name was chosen for
it. such a binder is only found by its number. it is never found by its spelling: a name without a
number below it is a global one, which may be spelled the same.
-}
resolveBinder :: Scope -> Identifier -> Resolver (Identifier, Scope)
resolveBinder scope binder = do
    numbers <- get
    case (Map.lookup binder (chosenNames numbers), identifierLocalId binder) of
        (Just chosen, _) -> pure (chosen, Map.insert binder chosen scope)
        (Nothing, Just _) | not (renumbersAll numbers) -> pure (binder, Map.delete binder scope)
        _ -> do
            put numbers{nextNumber = nextNumber numbers + numberStep numbers}
            let resolvedBinder = localIdentifier (LocalId (nextNumber numbers)) binder
            pure (resolvedBinder, Map.insert binder resolvedBinder scope)

{- | resolves pattern binders and all expressions scoped by one case branch.
each branch starts from the same outer scope and receives fresh local ids.
-}
resolveBranch :: Scope -> CaseBranch -> Resolver CaseBranch
resolveBranch scope (CaseBranch pattern rhss statements) = do
    (resolvedPattern, patternScope) <- resolvePattern scope pattern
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
        (resolvedPattern, patternScope) <- resolvePattern scope pattern
        (resolvedRemaining, finalScope) <- resolveGuards patternScope remaining
        pure (PatGuard resolvedPattern resolvedCondition : resolvedRemaining, finalScope)

{- | resolves pattern variables from left to right, each one shadowing any
earlier variable of the same spelling, in the patterns of one clause or branch.
a name that repeats gets its own id, so the body reads the last occurrence, as a
case branch does for a name that an outer scope already has. a repeated name
therefore never decides which argument a clause reads.
-}
resolvePattern :: Scope -> Pattern -> Resolver (Pattern, Scope)
resolvePattern scope pattern = case pattern of
    PatVar name -> do
        (resolvedName, extendedScope) <- resolveBinder scope name
        pure (PatVar resolvedName, extendedScope)
    PatAs name inner -> do
        (resolvedName, nameScope) <- resolveBinder scope name
        (resolvedInner, innerScope) <- resolvePattern nameScope inner
        pure (PatAs resolvedName resolvedInner, innerScope)
    PatHidden name -> do
        (resolvedName, extendedScope) <- resolveBinder scope name
        pure (PatHidden resolvedName, extendedScope)
    PatCon constructor arguments -> do
        (resolvedArguments, extendedScope) <- resolvePatterns scope arguments
        pure (PatCon constructor resolvedArguments, extendedScope)
    PatTuple elements -> do
        (resolvedElements, extendedScope) <- resolvePatterns scope elements
        pure (PatTuple resolvedElements, extendedScope)
    PatList elements -> do
        (resolvedElements, extendedScope) <- resolvePatterns scope elements
        pure (PatList resolvedElements, extendedScope)
    _ -> pure (pattern, scope)

-- | resolves pattern elements from left to right under accumulated bindings.
resolvePatterns :: Scope -> [Pattern] -> Resolver ([Pattern], Scope)
resolvePatterns scope [] = pure ([], scope)
resolvePatterns scope (pattern : remaining) = do
    (resolvedPattern, patternScope) <- resolvePattern scope pattern
    (resolvedRemaining, finalScope) <- resolvePatterns patternScope remaining
    pure (resolvedPattern : resolvedRemaining, finalScope)

{- | resolves mutually visible local declarations before their use sites.
all names are allocated first so recursive definitions share stable ids.
-}
resolveLocalStatements :: Scope -> [Statement] -> Resolver ([Statement], Scope)
resolveLocalStatements scope statements = do
    (extendedScope, _) <- allocateStatementNames scope Map.empty (concatMap localStatementNames statements)
    resolvedStatements <- traverse (resolveLocalStatement extendedScope) statements
    pure (resolvedStatements, extendedScope)

-- | allocates one identity per distinct local declaration name.
allocateStatementNames :: Scope -> Map Identifier Identifier -> [Identifier] -> Resolver (Scope, Map Identifier Identifier)
allocateStatementNames scope allocated [] = pure (scope, allocated)
allocateStatementNames scope allocated (name : remaining) =
    case Map.lookup name allocated of
        Just _ -> allocateStatementNames scope allocated remaining
        Nothing -> do
            (resolvedName, extendedScope) <- resolveBinder scope name
            allocateStatementNames extendedScope (Map.insert name resolvedName allocated) remaining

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
    (resolvedPatterns, patternScope) <- resolvePatterns scope patterns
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
                | otherwise = Map.insert (Identifier (unIdentifier binder)) binder current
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
    PatHidden name -> [name]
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
