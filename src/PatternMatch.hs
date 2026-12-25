{-# LANGUAGE OverloadedStrings #-}

{-
author: Walter Linhares
created: 2026-11-15
modified: 2026-12-24
-}

module PatternMatch (compileCaseBranches, compileClauses, normalizePattern) where

import AST (CaseBranch (..), Clause (..), Expression (..), Guard (..), GuardedRhs (..), Identifier (..), Literal (..), Pattern (..), Statement (..), Visibility (..), isSourceIdentifier)
import Data.List (nub)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import qualified Data.Text as Text
import SourceResolution (resolveExpression)
import Substitution (freeVariables, freshIdentifier, freshLocalIdentifier, patternBindings, statementBindings, substitute)

{- | compiles clauses and resolves any binders introduced by pattern expansion.
source binders keep their identities, while generated binders receive fresh
typed ids before the resulting expression reaches elaboration.
-}
compileClauses :: Maybe Expression -> [Clause] -> Expression
compileClauses maybeType clauses = resolveExpression (compileClausesRaw maybeType clauses)

-- | converts clause rows to lambdas and nested cases before local resolution.
compileClausesRaw :: Maybe Expression -> [Clause] -> Expression
compileClausesRaw _ [] = Hole Nothing
compileClausesRaw maybeType clauses =
    foldr
        (\(visibility, name, binderType) body -> Lambda visibility name binderType body)
        (compileMatrixWithBound (Hole Nothing) bound (permuteColumns order args) (map (permuteRow order) rows))
        binders
  where
    binders = clauseBinders maybeType args
    rows = map clauseRow clauses
    order = columnOrder args binders
    signatureBinderNames = case maybeType of
        Just ty -> Set.fromList [name | (_, name, _) <- piBinders ty]
        Nothing -> Set.empty
    usedNames =
        Set.unions
            [ signatureBinderNames
            , Set.unions (map rowNames (map clauseRow clauses))
            , maybe Set.empty freeVariables maybeType
            ]
    reservedDisplays = case maybeType of
        Just ty ->
            Set.union
                (Set.fromList [unIdentifier name | (visibility, name, _) <- piBinders ty, visibility /= Explicit])
                (Set.map unIdentifier (freeVariables ty))
        Nothing -> Set.empty
    args = pickArgNames reservedDisplays usedNames clauses (maximum (0 : map (length . clausePats) clauses)) 0
    bound = Set.union signatureBinderNames (Set.fromList args)

{- | chooses the order in which the columns of a clause matrix are matched.
a column whose declared type mentions the variable of an earlier column is matched before that
column, so the index of a family is still a variable when its proof is matched and the proof
refines it. matching the index first would substitute a constructor term for the variable in the
type of the proof, and a case on an indexed family needs a variable index. the order is the
written one when no type depends on an earlier column. the result lists the original column of
each matched position.
-}
columnOrder :: [Identifier] -> [(Visibility, Identifier, Maybe Expression)] -> [Int]
columnOrder args binders = foldl placeColumn [] [0 .. length args - 1]
  where
    declaredTypes = Map.fromList [(name, declared) | (Explicit, name, Just declared) <- binders]
    mentionedBy column = case Map.lookup (args !! column) declaredTypes of
        Just declared -> freeVariables declared
        Nothing -> Set.empty
    placeColumn placed column =
        let (before, rest) = break (mentions column) placed
         in before ++ [column] ++ rest
    mentions column earlier = Set.member (args !! earlier) (mentionedBy column)

-- | reorders the arguments of a clause matrix as chosen by the column order.
permuteColumns :: [Int] -> [a] -> [a]
permuteColumns order items = [items !! column | column <- order]

-- | reorders the patterns of one clause row as chosen by the column order; a missing pattern is a wildcard.
permuteRow :: [Int] -> ([Pattern], [GuardedRhs], [Statement]) -> ([Pattern], [GuardedRhs], [Statement])
permuteRow order (patterns, rhss, wheres) = ([patternAt column patterns | column <- order], rhss, wheres)

-- | chooses source argument names when safe and fresh names otherwise.
pickArgNames :: Set.Set Text.Text -> Set.Set Identifier -> [Clause] -> Int -> Int -> [Identifier]
pickArgNames reservedDisplays used clauses arity index
    | index >= arity = []
    | otherwise =
        let candidate = inferNameAt clauses index
            hasSourceBinder = any (isVariablePattern . patternAt index . clausePats) clauses
            chosen =
                if hasSourceBinder && isSafeArgName reservedDisplays clauses index candidate
                    then candidate
                    else freshArgName used index
         in chosen : pickArgNames reservedDisplays (Set.insert chosen used) clauses arity (index + 1)

-- | creates a synthetic argument with a fresh typed local identity.
freshArgName :: Set.Set Identifier -> Int -> Identifier
freshArgName used index =
    freshLocalIdentifier (Identifier ("_arg" <> Text.pack (show index))) used

-- | checks that an argument display name avoids hidden binders and row captures.
isSafeArgName :: Set.Set Text.Text -> [Clause] -> Int -> Identifier -> Bool
isSafeArgName reservedDisplays clauses index candidate =
    Set.notMember (unIdentifier candidate) reservedDisplays
        && not (any (boundInOtherCol index candidate) clauses)
        && not (any (freeWithoutCol index candidate) clauses)

-- | detects a candidate bound by a different pattern column.
boundInOtherCol :: Int -> Identifier -> Clause -> Bool
boundInOtherCol index candidate (Clause _ patterns _ _) =
    any (\(column, pattern) -> column /= index && candidate `elem` patternBindings pattern) (zip [0 ..] patterns)

-- | detects a free use that would be captured outside its pattern column.
freeWithoutCol :: Int -> Identifier -> Clause -> Bool
freeWithoutCol index candidate (Clause _ patterns rhss wheres) =
    let boundAtIndex = candidate `elem` patternBindings (patternAt index patterns)
        bodyFree = Set.unions (map freeInRhs rhss ++ map freeInStmt wheres)
     in not boundAtIndex && Set.member candidate bodyFree

-- | collects free names from guarded bodies under prior pattern guards.
freeInRhs :: GuardedRhs -> Set.Set Identifier
freeInRhs (GuardedRhs guards body) = go guards
  where
    go [] = freeVariables body
    go (BoolGuard expression : rest) = Set.union (freeVariables expression) (go rest)
    go (PatGuard pattern expression : rest) =
        Set.union (freeVariables expression) (foldr Set.delete (go rest) (patternBindings pattern))

-- | collects free names from a local statement body.
freeInStmt :: Statement -> Set.Set Identifier
freeInStmt (TypeSignature _ ty) = freeVariables ty
freeInStmt (Definition _ _ maybeType expression) =
    Set.union (maybe Set.empty freeVariables maybeType) (freeVariables expression)
freeInStmt (FunctionDefinition _ _ maybeType clauses) =
    Set.unions (maybe Set.empty freeVariables maybeType : map freeInSubClause clauses)
  where
    freeInSubClause (Clause _ patterns rhss wheres) =
        foldr Set.delete (Set.unions (map freeInRhs rhss ++ map freeInStmt wheres)) (concatMap patternBindings patterns)
freeInStmt (Evaluation expression) = freeVariables expression
freeInStmt _ = Set.empty

-- | converts a clause to the row representation used by matrix compilation.
clauseRow :: Clause -> ([Pattern], [GuardedRhs], [Statement])
clauseRow clause =
    (map normalizePattern (clausePats clause), clauseGuards clause, clauseWheres clause)

-- | returns the guarded bodies from a clause.
clauseGuards :: Clause -> [GuardedRhs]
clauseGuards (Clause _ _ rhss _) = rhss

-- | returns the local declarations from a clause.
clauseWheres :: Clause -> [Statement]
clauseWheres (Clause _ _ _ wheres) = wheres

-- | extracts the dependent binder telescope from a function type.
piBinders :: Expression -> [(Visibility, Identifier, Expression)]
piBinders (Located _ expression) = piBinders expression
piBinders (Pi visibility parameter domain codomain) =
    (visibility, parameter, domain) : piBinders codomain
piBinders _ = []

-- | assigns explicit patterns to signature binders and preserves hidden ones.
clauseBinders :: Maybe Expression -> [Identifier] -> [(Visibility, Identifier, Maybe Expression)]
clauseBinders (Just ty) explicitArgs = assignExplicit explicitArgs (piBinders ty)
clauseBinders Nothing explicitArgs = [(Explicit, arg, Nothing) | arg <- explicitArgs]

-- | infers the source binder name for one pattern column.
inferNameAt :: [Clause] -> Int -> Identifier
inferNameAt clauses index =
    case [name | clause <- clauses, PatVar name <- [patternAt index (clausePats clause)]] of
        name : _ -> name
        [] -> Identifier ("_arg" <> Text.pack (show index))

-- | retrieves a pattern column or a wildcard when it is absent.
patternAt :: Int -> [Pattern] -> Pattern
patternAt index patterns = if index < length patterns then patterns !! index else PatWild

-- | expands tuple and list syntax into constructor patterns.
normalizePattern :: Pattern -> Pattern
normalizePattern (PatList []) = PatCon (Identifier "[]") []
normalizePattern (PatList (pattern : patterns)) =
    PatCon (Identifier ":") [normalizePattern pattern, normalizePattern (PatList patterns)]
normalizePattern (PatTuple []) = PatCon (Identifier "Unit") []
normalizePattern (PatTuple [pattern]) = normalizePattern pattern
normalizePattern (PatTuple (firstPattern : patterns)) =
    PatCon (Identifier "Pair") [normalizePattern firstPattern, normalizePattern (PatTuple patterns)]
normalizePattern (PatAs name pattern) = PatAs name (normalizePattern pattern)
normalizePattern (PatLit (LitString stringValue)) = stringPattern stringValue
normalizePattern (PatCon name patterns) = PatCon name (map normalizePattern patterns)
normalizePattern pattern = pattern

-- | expands a string pattern into character and list constructors.
stringPattern :: Text.Text -> Pattern
stringPattern stringValue = case Text.uncons stringValue of
    Nothing -> PatCon (Identifier "[]") []
    Just (character, rest) -> PatCon (Identifier ":") [PatLit (LitChar character), stringPattern rest]

-- | pairs remaining patterns with explicit signature binders.
assignExplicit ::
    [Identifier] ->
    [(Visibility, Identifier, Expression)] ->
    [(Visibility, Identifier, Maybe Expression)]
assignExplicit remaining [] = [(Explicit, arg, Nothing) | arg <- remaining]
-- binders after the last pattern remain available for the body to introduce.
assignExplicit [] _ = []
assignExplicit remaining@(arg : more) ((visibility, name, domain) : rest)
    | visibility == Explicit =
        let rest' = if arg == name then rest else substTelescope (Set.fromList more) name arg rest
         in (Explicit, arg, Just domain) : assignExplicit more rest'
    | otherwise = (visibility, name, Just domain) : assignExplicit remaining rest

-- | substitutes one telescope binder while avoiding capture in later domains.
substTelescope ::
    Set.Set Identifier ->
    Identifier ->
    Identifier ->
    [(Visibility, Identifier, Expression)] ->
    [(Visibility, Identifier, Expression)]
substTelescope _ _ _ [] = []
substTelescope extraAvoid old new ((visibility, name, domain) : rest) =
    let updatedDomain = substitute old (Variable new) domain
     in if name == old
            then (visibility, name, updatedDomain) : rest
            else
                if name == new && telescopeHasFree old rest
                    then
                        let avoid = Set.unions [extraAvoid, Set.fromList [old, new], telescopeNames rest]
                            fresh = freshIdentifier name avoid
                            renamedRest = substTelescope extraAvoid name fresh rest
                            updatedRest = substTelescope extraAvoid old new renamedRest
                         in (visibility, fresh, updatedDomain) : updatedRest
                    else (visibility, name, updatedDomain) : substTelescope extraAvoid old new rest

-- | checks whether a binder remains free in the rest of a telescope.
telescopeHasFree :: Identifier -> [(Visibility, Identifier, Expression)] -> Bool
telescopeHasFree _ [] = False
telescopeHasFree target ((_, name, dom) : rest) =
    Set.member target (freeVariables dom) || (name /= target && telescopeHasFree target rest)

-- | collects binder names from a dependent telescope.
telescopeNames :: [(Visibility, Identifier, Expression)] -> Set.Set Identifier
telescopeNames = foldr (\(_, name, dom) acc -> Set.insert name (Set.union (freeVariables dom) acc)) Set.empty

-- | compiles case branches and resolves generated binders before elaboration.
compileCaseBranches :: Identifier -> [CaseBranch] -> Expression
compileCaseBranches scrutinee branches = resolveExpression compiled
  where
    compiled =
        compileMatrixWithFallback
            (Case (Variable scrutinee) Nothing [])
            [scrutinee]
            [([normalizePattern (branchPattern branch)], branchRhss branch, branchWhere branch) | branch <- branches]

-- | starts matrix compilation with an empty set of surrounding bindings.
compileMatrixWithFallback ::
    Expression ->
    [Identifier] ->
    [([Pattern], [GuardedRhs], [Statement])] ->
    Expression
compileMatrixWithFallback fallback initialArgs =
    compileMatrixWithBound fallback (Set.fromList initialArgs) initialArgs

-- | compiles rows while tracking names already bound by enclosing branches.
compileMatrixWithBound ::
    Expression ->
    Set.Set Identifier ->
    [Identifier] ->
    [([Pattern], [GuardedRhs], [Statement])] ->
    Expression
compileMatrixWithBound fallback bound args rows = case (args, rows) of
    (_, []) -> fallback
    ([], _) -> compileRows bound [(rhss, wheres) | (_, rhss, wheres) <- rows] fallback
    (arg : rest, _)
        | all (isVariablePattern . headPattern . rowPatterns) rows ->
            compileMatrixWithBound
                fallback
                bound
                rest
                [ (dropFirstPattern ps, rhss', wheres')
                | (ps, rhss, wheres) <- rows
                , let (rhss', wheres') = substInto arg (headPattern ps) rhss wheres
                ]
        | otherwise ->
            Case
                (Variable arg)
                Nothing
                (map (makeBranch fallback bound arg rest rows) (constructorPatterns rows) ++ fallbackBranch fallback bound rest arg rows)

-- | collects distinct constructor shapes in first-seen row order.
constructorPatterns :: [([Pattern], [GuardedRhs], [Statement])] -> [Pattern]
constructorPatterns rows =
    nub
        [ patternShape (headPattern (rowPatterns row))
        | row <- rows
        , not (isFallback (headPattern (rowPatterns row)))
        ]

-- | creates the wildcard branch when a row has a variable-like head.
fallbackBranch :: Expression -> Set.Set Identifier -> [Identifier] -> Identifier -> [([Pattern], [GuardedRhs], [Statement])] -> [CaseBranch]
fallbackBranch fallback bound args scrutinee rows
    | any (isFallback . headPattern . rowPatterns) rows =
        [ CaseBranch
            PatWild
            [ GuardedRhs
                []
                ( compileMatrixWithBound
                    fallback
                    bound
                    args
                    [ (dropFirstPattern patterns, updatedRhss, updatedWheres)
                    | (patterns, rhss, wheres) <- rows
                    , isFallback (headPattern patterns)
                    , let (updatedRhss, updatedWheres) = substInto scrutinee (headPattern patterns) rhss wheres
                    ]
                )
            ]
            []
        ]
    | otherwise = []

-- | creates and recursively compiles one constructor branch.
makeBranch :: Expression -> Set.Set Identifier -> Identifier -> [Identifier] -> [([Pattern], [GuardedRhs], [Statement])] -> Pattern -> CaseBranch
makeBranch fallback bound scrutinee args rows pattern =
    let childArgs = constructorArguments bound scrutinee args rows pattern
        branchPat = branchShape pattern childArgs
        branchRows =
            [ (rest, rhss, wheres)
            | row <- rows
            , Just (rest, rhss, wheres) <- [specialize pattern childArgs row scrutinee]
            ]
     in CaseBranch branchPat [GuardedRhs [] (compileMatrixWithBound fallback (foldr Set.insert bound childArgs) (childArgs ++ args) branchRows)] []

-- | allocates typed local names for the children of a constructor pattern.
constructorArguments :: Set.Set Identifier -> Identifier -> [Identifier] -> [([Pattern], [GuardedRhs], [Statement])] -> Pattern -> [Identifier]
constructorArguments bound scrutinee args rows (PatCon _ patterns) =
    allocateArgs (Set.insert scrutinee (Set.unions (bound : Set.fromList args : map rowNames rows))) 0 (length patterns)
constructorArguments _ _ _ _ _ = []

-- | allocates a sequence of fresh typed local identities.
allocateArgs :: Set.Set Identifier -> Int -> Int -> [Identifier]
allocateArgs used index count
    | index >= count = []
    | otherwise =
        let name = freshLocalIdentifier (Identifier ("_pat" <> Text.pack (show index))) used
         in name : allocateArgs (Set.insert name used) (index + 1) count

-- | collects all names relevant to avoiding capture in a clause row.
rowNames :: ([Pattern], [GuardedRhs], [Statement]) -> Set.Set Identifier
rowNames (patterns, rhss, wheres) =
    Set.unions
        ( Set.fromList (concatMap patternBindings patterns)
            : map freeVariablesRhs rhss
            ++ map freeVariablesStmt wheres
        )

-- | collects free variables and guard references from a guarded body.
freeVariablesRhs :: GuardedRhs -> Set.Set Identifier
freeVariablesRhs (GuardedRhs guards body) =
    Set.unions (freeVariables body : map freeVariablesGuard guards)

-- | collects free variables from a guard expression and its pattern.
freeVariablesGuard :: Guard -> Set.Set Identifier
freeVariablesGuard (BoolGuard expression) = freeVariables expression
freeVariablesGuard (PatGuard pat expression) =
    Set.union (freeVariables expression) (Set.fromList (patternBindings pat))

-- | collects free variables from supported local statement forms.
freeVariablesStmt :: Statement -> Set.Set Identifier
freeVariablesStmt statement = case statement of
    Definition _ _ _ body -> freeVariables body
    FunctionDefinition _ _ _ clauses ->
        Set.unions [Set.unions (map freeVariablesRhs (clauseRhss clause)) | clause <- clauses]
    FunctionClause clause -> Set.unions (map freeVariablesRhs (clauseRhss clause))
    _ -> Set.empty

-- | replaces a constructor's children with the allocated branch binders. a hidden field stays hidden.
branchShape :: Pattern -> [Identifier] -> Pattern
branchShape (PatCon constructor patterns) names = PatCon constructor (zipWith named patterns names)
  where
    named pattern name = case pattern of
        PatHidden _ -> PatHidden name
        _ -> PatVar name
branchShape pattern _ = pattern

-- | compiles guarded rows and local declarations in source order.
compileRows :: Set.Set Identifier -> [([GuardedRhs], [Statement])] -> Expression -> Expression
compileRows _ [] fallback = fallback
compileRows bound ((rhss, wheres) : rest) fallback =
    let bound' = foldr Set.insert bound (concatMap statementBindings wheres)
     in wrapWhere wheres (compileRhss bound' rhss (compileRows bound rest fallback))

-- | compiles the guarded alternatives for one row.
compileRhss :: Set.Set Identifier -> [GuardedRhs] -> Expression -> Expression
compileRhss _ [] fallback = fallback
compileRhss bound (GuardedRhs guards body : rest) fallback =
    compileGuards bound guards body (compileRhss bound rest fallback)

-- | compiles guards into cases whose failure continues to the next row.
compileGuards :: Set.Set Identifier -> [Guard] -> Expression -> Expression -> Expression
compileGuards _ [] body _ = body
compileGuards bound (BoolGuard condition : guards) body fallback
    | isAlwaysTrueGuard bound condition = compileGuards bound guards body fallback
    | otherwise =
        Case
            condition
            Nothing
            [ CaseBranch (PatCon (Identifier "True") []) [GuardedRhs [] (compileGuards bound guards body fallback)] []
            , CaseBranch (PatCon (Identifier "False") []) [GuardedRhs [] fallback] []
            ]
compileGuards bound (PatGuard pat expression : guards) body fallback =
    let bound' = foldr Set.insert bound (patternBindings pat)
     in Case
            expression
            Nothing
            [ CaseBranch pat [GuardedRhs [] (compileGuards bound' guards body fallback)] []
            , CaseBranch PatWild [GuardedRhs [] fallback] []
            ]

-- | recognizes guards already known to be true outside local bindings.
isAlwaysTrueGuard :: Set.Set Identifier -> Expression -> Bool
isAlwaysTrueGuard bound (Located _ inner) = isAlwaysTrueGuard bound inner
isAlwaysTrueGuard bound (Variable ident@(Identifier name)) =
    Set.notMember ident bound && isSourceIdentifier ident && (name == "otherwise" || name == "True")
isAlwaysTrueGuard _ _ = False

-- | wraps a body in a branch that establishes local declarations.
wrapWhere :: [Statement] -> Expression -> Expression
wrapWhere [] body = body
wrapWhere wheres body =
    Case (Literal (LitInt 0)) Nothing [CaseBranch PatWild [GuardedRhs [] body] wheres]

-- | removes binder names and children to compare constructor shapes.
patternShape :: Pattern -> Pattern
patternShape (PatAs _ pat) = patternShape pat
patternShape (PatCon constructor patterns) = PatCon constructor (map childShape patterns)
  where
    childShape child = case child of
        PatHidden _ -> PatHidden (Identifier "_")
        _ -> PatWild
patternShape pattern = pattern

-- | returns the immediate child patterns of a constructor.
patternChildren :: Pattern -> [Pattern]
patternChildren (PatCon _ patterns) = patterns
patternChildren _ = []

-- | specializes a clause row against one chosen constructor pattern.
specialize ::
    Pattern ->
    [Identifier] ->
    ([Pattern], [GuardedRhs], [Statement]) ->
    Identifier ->
    Maybe ([Pattern], [GuardedRhs], [Statement])
specialize _ _ ([], _, _) _ = Nothing
specialize wanted childArgs (pat : rest, rhss, wheres) scrutinee =
    specializeHead pat rest rhss wheres
  where
    specializeHead (PatAs name inner) remaining currentRhss currentWheres =
        case specialize wanted childArgs (inner : remaining, currentRhss, currentWheres) scrutinee of
            Just (patterns, updatedRhss, updatedWheres) ->
                Just (patterns, map (substituteRhs name scrutinee) updatedRhss, map (substituteStmt name scrutinee) updatedWheres)
            Nothing -> Nothing
    specializeHead PatWild remaining currentRhss currentWheres =
        Just (replicate (length childArgs) PatWild ++ remaining, currentRhss, currentWheres)
    specializeHead (PatHidden name) remaining currentRhss currentWheres =
        specializeHead (PatVar name) remaining currentRhss currentWheres
    specializeHead (PatVar name) remaining currentRhss currentWheres =
        Just
            ( replicate (length childArgs) PatWild ++ remaining
            , map (substituteRhs name scrutinee) currentRhss
            , map (substituteStmt name scrutinee) currentWheres
            )
    specializeHead candidatePattern remaining currentRhss currentWheres
        | sameShape wanted candidatePattern = Just (patternChildren candidatePattern ++ remaining, currentRhss, currentWheres)
        | otherwise = Nothing

-- | substitutes a matched variable through guarded bodies and declarations.
substInto ::
    Identifier ->
    Pattern ->
    [GuardedRhs] ->
    [Statement] ->
    ([GuardedRhs], [Statement])
substInto scrutinee (PatVar name) rhss wheres =
    (map (substituteRhs name scrutinee) rhss, map (substituteStmt name scrutinee) wheres)
substInto scrutinee (PatAs name inner) rhss wheres =
    let (updatedRhss, updatedWheres) = substInto scrutinee inner rhss wheres
     in (map (substituteRhs name scrutinee) updatedRhss, map (substituteStmt name scrutinee) updatedWheres)
substInto scrutinee (PatHidden name) rhss wheres = substInto scrutinee (PatVar name) rhss wheres
substInto _ _ rhss wheres = (rhss, wheres)

-- | substitutes through a guarded body unless an earlier guard shadows it.
substituteRhs :: Identifier -> Identifier -> GuardedRhs -> GuardedRhs
substituteRhs variable scrutinee (GuardedRhs guards body) =
    let (updatedGuards, shadowed) = substituteGuards variable scrutinee guards
        updatedBody = if shadowed then body else substitute variable (Variable scrutinee) body
     in GuardedRhs updatedGuards updatedBody

-- | substitutes through guards until a pattern binds the target name.
substituteGuards :: Identifier -> Identifier -> [Guard] -> ([Guard], Bool)
substituteGuards _ _ [] = ([], False)
substituteGuards variable scrutinee (BoolGuard condition : guards) =
    let (updatedGuards, shadowed) = substituteGuards variable scrutinee guards
     in (BoolGuard (substitute variable (Variable scrutinee) condition) : updatedGuards, shadowed)
substituteGuards variable scrutinee (PatGuard pat expression : guards) =
    let updatedExpression = substitute variable (Variable scrutinee) expression
     in if variable `elem` patternBindings pat
            then (PatGuard pat updatedExpression : guards, True)
            else
                let (updatedGuards, shadowed) = substituteGuards variable scrutinee guards
                 in (PatGuard pat updatedExpression : updatedGuards, shadowed)

-- | substitutes through a local statement while preserving declaration names.
substituteStmt :: Identifier -> Identifier -> Statement -> Statement
substituteStmt variable scrutinee statement = case statement of
    TypeSignature name ty -> TypeSignature name (substitute variable (Variable scrutinee) ty)
    Definition partial name ty definition ->
        Definition partial name (fmap (substitute variable (Variable scrutinee)) ty) (substitute variable (Variable scrutinee) definition)
    FunctionDefinition partial name ty clauses ->
        FunctionDefinition partial name (fmap (substitute variable (Variable scrutinee)) ty) (map (substituteClause variable scrutinee) clauses)
    FunctionClause clause -> FunctionClause (substituteClause variable scrutinee clause)
    Evaluation expression -> Evaluation (substitute variable (Variable scrutinee) expression)
    other -> other

-- | substitutes through clause bodies unless one of its patterns shadows.
substituteClause :: Identifier -> Identifier -> Clause -> Clause
substituteClause variable scrutinee (Clause name patterns rhss wheres)
    | variable `elem` concatMap patternBindings patterns = Clause name patterns rhss wheres
    | otherwise =
        Clause name patterns (map (substituteRhs variable scrutinee) rhss) (map (substituteStmt variable scrutinee) wheres)

-- | returns the pattern list carried by a clause row.
rowPatterns :: ([Pattern], [GuardedRhs], [Statement]) -> [Pattern]
rowPatterns (patterns, _, _) = patterns

-- | returns the first pattern in a row or a wildcard for an empty row.
headPattern :: [Pattern] -> Pattern
headPattern [] = PatWild
headPattern (pattern : _) = pattern

-- | removes the leading pattern from a row.
dropFirstPattern :: [Pattern] -> [Pattern]
dropFirstPattern [] = []
dropFirstPattern (_ : patterns) = patterns

-- | identifies patterns that bind a value without inspecting its shape.
isVariablePattern :: Pattern -> Bool
isVariablePattern (PatVar _) = True
isVariablePattern PatWild = True
isVariablePattern (PatHidden _) = True
isVariablePattern (PatAs _ p) = isVariablePattern p
isVariablePattern _ = False

-- | identifies wildcard and variable patterns that match every value.
isFallback :: Pattern -> Bool
isFallback (PatVar _) = True
isFallback PatWild = True
isFallback (PatHidden _) = True
isFallback (PatAs _ p) = isFallback p
isFallback _ = False

-- | compares constructor shape while ignoring binder names.
sameShape :: Pattern -> Pattern -> Bool
sameShape (PatCon a _) (PatCon b _) = a == b
sameShape (PatLit a) (PatLit b) = a == b
sameShape _ _ = False
