{-# LANGUAGE OverloadedStrings #-}

{-
author: Walter Linhares
created: 2026-11-15
modified: 2026-12-25
-}

module PatternMatch (KnownTrue, compileCaseBranches, compileCaseBranchesOr, compileClauses, defaultPatternBinder, noKnownGuard, normalizePattern, throughDefault) where

import AST (CaseBranch (..), Clause (..), Expression (..), Guard (..), GuardedRhs (..), Identifier (..), Literal (..), Pattern (..), Statement (..), Visibility (..))
import Data.List (nub)
import qualified Data.Map.Strict as Map
import Data.Maybe (isJust)
import qualified Data.Set as Set
import qualified Data.Text as Text
import FloatLiteral (floatFromNumber)
import SourceResolution (resolveExpression)
import Substitution (freeVariables, freeVariablesRhs, freeVariablesStmt, freshIdentifier, freshLocalIdentifier, patternBindings, statementBindings, substitute, substituteClause)

{- | tells whether a name is defined as true, for the guards of a match.

a guard that is a name with this property is left out, so the match has an answer although no row
follows. what a name means is known only to the caller, who has its definition; how it is spelled says
nothing, since every module may define its own.
-}
type KnownTrue = Identifier -> Bool

-- | the answer of a caller that has no definitions. it keeps every guard, which never changes what a match gives.
noKnownGuard :: KnownTrue
noKnownGuard = const False

{- | compiles clauses and resolves any binders introduced by pattern expansion.
source binders keep their identities, while generated binders receive fresh
typed ids before the resulting expression reaches elaboration.
-}
compileClauses :: KnownTrue -> Maybe Expression -> [Clause] -> Expression
compileClauses known maybeType clauses = resolveExpression (compileClausesRaw known maybeType clauses)

-- | converts clause rows to lambdas and nested cases before local resolution.
compileClausesRaw :: KnownTrue -> Maybe Expression -> [Clause] -> Expression
compileClausesRaw _ _ [] = Hole Nothing
compileClausesRaw known maybeType clauses =
    foldr
        (\(visibility, name, binderType) body -> Lambda visibility name binderType body)
        (compileMatrixWithBound (Hole Nothing) bound (permuteColumns order args) (map (permuteRow order) rows))
        binders
  where
    binders = clauseBinders maybeType args
    rows = map (settleGuards known bound . clauseRow) clauses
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
        bodyFree = Set.unions (map freeVariablesRhs rhss ++ map freeVariablesStmt wheres)
     in not boundAtIndex && Set.member candidate bodyFree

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

{- | the branches up to the first one that fits every value, which is the last that can run.
the core and the compiler read the default of a match last, wherever it stands, so nothing may follow it.
-}
throughDefault :: [CaseBranch] -> [CaseBranch]
throughDefault branches = case break fitsAll branches of
    (before, first : _) -> before ++ [first]
    (before, []) -> before
  where
    fitsAll branch = case branch of
        CaseBranch pat [GuardedRhs [] _] _ -> isJust (defaultPatternBinder pat)
        _ -> False

-- | the name that a pattern gives to a value of any form, or nothing when the pattern does not fit every value.
defaultPatternBinder :: Pattern -> Maybe (Maybe Identifier)
defaultPatternBinder pat = case pat of
    PatWild -> Just Nothing
    PatVar name -> Just (Just name)
    PatAs name PatWild -> Just (Just name)
    _ -> Nothing

-- | compiles case branches and resolves generated binders before elaboration.
compileCaseBranches :: KnownTrue -> Identifier -> [CaseBranch] -> Expression
compileCaseBranches known scrutinee = compileCaseBranchesOr known (Case (Variable scrutinee) Nothing []) scrutinee

-- | the same with the term that stands for the case that no branch fits.
compileCaseBranchesOr :: KnownTrue -> Expression -> Identifier -> [CaseBranch] -> Expression
compileCaseBranchesOr known noBranch scrutinee branches = resolveExpression compiled
  where
    compiled =
        compileMatrixWithFallback
            noBranch
            [scrutinee]
            [settleGuards known (Set.singleton scrutinee) ([normalizePattern (branchPattern branch)], branchRhss branch, branchWhere branch) | branch <- branches]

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
                [substInto arg (headPattern ps) (dropFirstPattern ps) rhss wheres | (ps, rhss, wheres) <- rows]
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
                    [substInto scrutinee (headPattern patterns) (dropFirstPattern patterns) rhss wheres | (patterns, rhss, wheres) <- rows, isFallback (headPattern patterns)]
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

{- | collects the names that a new variable of a clause row has to avoid.
the rows after it are compiled below its guards and local definitions, so the names that these bind
count as well.
-}
rowNames :: ([Pattern], [GuardedRhs], [Statement]) -> Set.Set Identifier
rowNames (patterns, rhss, wheres) =
    Set.unions
        ( Set.fromList (concatMap patternBindings patterns ++ concatMap statementBindings wheres ++ concat [patternBindings pattern | GuardedRhs guards _ <- rhss, PatGuard pattern _ <- guards])
            : map freeVariablesRhs rhss
            ++ map freeVariablesStmt wheres
        )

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
compileGuards bound (BoolGuard condition : guards) body fallback =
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

{- | leaves out the guards of a row that are names defined as true.
a name that the row itself binds, in a pattern, a local definition or an earlier guard, is not the one that
the caller knows, and neither is one of the given names around the row.
-}
settleGuards :: KnownTrue -> Set.Set Identifier -> ([Pattern], [GuardedRhs], [Statement]) -> ([Pattern], [GuardedRhs], [Statement])
settleGuards known around (patterns, rhss, wheres) = (patterns, [GuardedRhs (settle rowBound guards) body | GuardedRhs guards body <- rhss], wheres)
  where
    rowBound = foldr Set.insert around (concatMap patternBindings patterns ++ concatMap statementBindings wheres)
    settle bound guards = case guards of
        BoolGuard condition : rest
            | isKnown bound condition -> settle bound rest
            | otherwise -> BoolGuard condition : settle bound rest
        PatGuard pat expression : rest -> PatGuard pat expression : settle (foldr Set.insert bound (patternBindings pat)) rest
        [] -> []
    isKnown bound condition = case condition of
        Located _ inner -> isKnown bound inner
        Variable name -> Set.notMember name bound && known name
        _ -> False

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
    specializeHead (PatAs name inner) remaining currentRhss currentWheres = do
        (patterns, bodies, locals) <- specialize wanted childArgs (inner : remaining, currentRhss, currentWheres) scrutinee
        pure (substInto scrutinee (PatVar name) patterns bodies locals)
    specializeHead pattern remaining currentRhss currentWheres
        | isVariablePattern pattern = Just (substInto scrutinee pattern (replicate (length childArgs) PatWild ++ remaining) currentRhss currentWheres)
    specializeHead candidatePattern remaining currentRhss currentWheres
        | sameShape wanted candidatePattern = Just (patternChildren candidatePattern ++ remaining, currentRhss, currentWheres)
        | otherwise = Nothing

{- | puts the scrutinee in the place of the variables that a pattern gives to the whole of it, in the rest of a row.
the patterns that are left and the local definitions bind names around the bodies, so the row is treated as one scope.
-}
substInto :: Identifier -> Pattern -> [Pattern] -> [GuardedRhs] -> [Statement] -> ([Pattern], [GuardedRhs], [Statement])
substInto scrutinee pattern remaining rhss wheres = case pattern of
    PatVar name -> replaced name (remaining, rhss, wheres)
    PatHidden name -> replaced name (remaining, rhss, wheres)
    PatAs name inner -> replaced name (substInto scrutinee inner remaining rhss wheres)
    _ -> (remaining, rhss, wheres)
  where
    replaced name (patterns, bodies, locals) =
        let Clause _ patterns' bodies' locals' = substituteClause name (Variable scrutinee) (Clause scrutinee patterns bodies locals)
         in (patterns', bodies', locals')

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
sameShape (PatLit (LitInt integer)) (PatLit (LitFloat floating)) = floatFromNumber (fromIntegral integer) == floating
sameShape (PatLit (LitFloat floating)) (PatLit (LitInt integer)) = floating == floatFromNumber (fromIntegral integer)
sameShape (PatLit left) (PatLit right) = left == right
sameShape _ _ = False
