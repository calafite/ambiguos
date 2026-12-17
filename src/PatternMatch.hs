{-# LANGUAGE OverloadedStrings #-}
module PatternMatch (compileCaseBranches, compileClauses, normalizePattern) where

import AST (CaseBranch (..), Clause (..), Expression (..), Guard (..), GuardedRhs (..), Identifier (..), Literal (..), Pattern (..), Statement (..), Visibility (..))
import Data.List (nub)
import qualified Data.Set as Set
import Substitution (freeVariables, freshIdentifier, patternBindings, statementBindings, substitute)
import qualified Data.Text as Text

-- | Compile a list of clauses into a nested lambda + case expression.
--
-- Each clause row carries its raw patterns, guarded right-hand sides, and
-- where statements.  Guards are compiled *inside* `compileMatrix` so that a
-- failed guard falls through to the next equation instead of silently
-- selecting the first body.
compileClauses :: Maybe Expression -> [Clause] -> Expression
compileClauses _ [] = Hole Nothing
compileClauses maybeType clauses =
    foldr (\(visibility, name, binderType) body -> Lambda visibility name binderType body)
        (compileMatrix args (map clauseRow clauses))
        (clauseBinders maybeType args)
  where
    implicitBinderNames = case maybeType of
        Just ty -> Set.fromList [name | (visibility, name, _) <- piBinders ty, visibility /= Explicit]
        Nothing -> Set.empty
    args = pickArgNames implicitBinderNames clauses (maximum (0 : map (length . clausePats) clauses)) 0

pickArgNames :: Set.Set Identifier -> [Clause] -> Int -> Int -> [Identifier]
pickArgNames used clauses arity index
    | index >= arity = []
    | otherwise =
        let candidate = inferNameAt clauses index
            chosen = if isSafeArgName used clauses index candidate then candidate else freshArgName used index
         in chosen : pickArgNames (Set.insert chosen used) clauses arity (index + 1)

freshArgName :: Set.Set Identifier -> Int -> Identifier
freshArgName used index =
    freshIdentifier (Identifier ("_arg" <> Text.pack (show index))) used

isSafeArgName :: Set.Set Identifier -> [Clause] -> Int -> Identifier -> Bool
isSafeArgName used clauses index candidate =
    Set.notMember candidate used
        && not (any (boundInOtherCol index candidate) clauses)
        && not (any (freeWithoutCol index candidate) clauses)

boundInOtherCol :: Int -> Identifier -> Clause -> Bool
boundInOtherCol index candidate (Clause _ patterns _ _) =
    any (\(column, pattern) -> column /= index && candidate `elem` patternBindings pattern) (zip [0 ..] patterns)

freeWithoutCol :: Int -> Identifier -> Clause -> Bool
freeWithoutCol index candidate (Clause _ patterns rhss wheres) =
    let boundAtIndex = candidate `elem` patternBindings (patternAt index patterns)
        bodyFree = Set.unions (map freeInRhs rhss ++ map freeInStmt wheres)
     in not boundAtIndex && Set.member candidate bodyFree

freeInRhs :: GuardedRhs -> Set.Set Identifier
freeInRhs (GuardedRhs guards body) = go guards
  where
    go [] = freeVariables body
    go (BoolGuard expression : rest) = Set.union (freeVariables expression) (go rest)
    go (PatGuard pattern expression : rest) =
        Set.union (freeVariables expression) (foldr Set.delete (go rest) (patternBindings pattern))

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

clauseRow :: Clause -> ([Pattern], [GuardedRhs], [Statement])
clauseRow clause =
    (map normalizePattern (clausePats clause), clauseGuards clause, clauseWheres clause)

clauseGuards :: Clause -> [GuardedRhs]
clauseGuards (Clause _ _ rhss _) = rhss

clauseWheres :: Clause -> [Statement]
clauseWheres (Clause _ _ _ wheres) = wheres

piBinders :: Expression -> [(Visibility, Identifier, Expression)]
piBinders (Located _ expression) = piBinders expression
piBinders (Pi visibility parameter domain codomain) =
    (visibility, parameter, domain) : piBinders codomain
piBinders _ = []

clauseBinders :: Maybe Expression -> [Identifier] -> [(Visibility, Identifier, Maybe Expression)]
clauseBinders (Just ty) explicitArgs = assignExplicit explicitArgs (piBinders ty)
clauseBinders Nothing explicitArgs = [(Explicit, arg, Nothing) | arg <- explicitArgs]

inferNameAt :: [Clause] -> Int -> Identifier
inferNameAt clauses index =
    case [name | clause <- clauses, PatVar name <- [patternAt index (clausePats clause)]] of
        name : _ -> name
        [] -> Identifier ("_arg" <> Text.pack (show index))

patternAt :: Int -> [Pattern] -> Pattern
patternAt index patterns = if index < length patterns then patterns !! index else PatWild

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

stringPattern :: Text.Text -> Pattern
stringPattern stringValue = case Text.uncons stringValue of
    Nothing -> PatCon (Identifier "[]") []
    Just (character, rest) -> PatCon (Identifier ":") [PatLit (LitChar character), stringPattern rest]

assignExplicit ::
    [Identifier] ->
    [(Visibility, Identifier, Expression)] ->
    [(Visibility, Identifier, Maybe Expression)]
assignExplicit remaining [] = [(Explicit, arg, Nothing) | arg <- remaining]
-- Binders after the last pattern are left to the body: it may bind them
-- itself (@idT = \{a} x -> x@), and the checker inserts the implicit
-- lambdas it does not bind, under the signature's names.
assignExplicit [] _ = []
assignExplicit remaining@(arg : more) ((visibility, name, domain) : rest)
    | visibility == Explicit =
        let rest' = if arg == name then rest else substTelescope (Set.fromList more) name arg rest
         in (Explicit, arg, Just domain) : assignExplicit more rest'
    | otherwise = (visibility, name, Just domain) : assignExplicit remaining rest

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

telescopeHasFree :: Identifier -> [(Visibility, Identifier, Expression)] -> Bool
telescopeHasFree _ [] = False
telescopeHasFree target ((_, name, dom) : rest) =
    Set.member target (freeVariables dom) || (name /= target && telescopeHasFree target rest)

telescopeNames :: [(Visibility, Identifier, Expression)] -> Set.Set Identifier
telescopeNames = foldr (\(_, name, dom) acc -> Set.insert name (Set.union (freeVariables dom) acc)) Set.empty

-- | Compile pattern matching and guarded fallthrough.
--
-- Rows are triples of (patterns, guarded RHSs, where statements).  When all
-- remaining heads are variable patterns we substitute the scrutinee into the
-- variables across *all* guards, bodies, and where statements, then recurse.
-- When a head is a constructor we build a Case and recurse into each branch.
-- When no patterns remain we chain the guarded RHSs sequentially so a failed
-- guard falls through to the next equation.
compileMatrix ::
    [Identifier] ->
    [([Pattern], [GuardedRhs], [Statement])] ->
    Expression
compileMatrix = compileMatrixWithFallback (Hole Nothing)

-- | Compile a single-column match over the branches of a @case@. Failing every
-- branch reaches an empty case on the scrutinee, the explicit unreachable
-- fallback.
compileCaseBranches :: Identifier -> [CaseBranch] -> Expression
compileCaseBranches scrutinee branches =
    compileMatrixWithFallback
        (Case (Variable scrutinee) Nothing [])
        [scrutinee]
        [([normalizePattern (branchPattern branch)], branchRhss branch, branchWhere branch) | branch <- branches]

compileMatrixWithFallback ::
    Expression ->
    [Identifier] ->
    [([Pattern], [GuardedRhs], [Statement])] ->
    Expression
compileMatrixWithFallback fallback initialArgs =
    compileMatrixWithBound fallback (Set.fromList initialArgs) initialArgs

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
            Case (Variable arg) Nothing
                (map (makeBranch fallback bound arg rest rows) (constructorPatterns rows) ++ fallbackBranch fallback bound rest arg rows)

constructorPatterns :: [([Pattern], [GuardedRhs], [Statement])] -> [Pattern]
constructorPatterns rows =
    nub
        [ patternShape (headPattern (rowPatterns row))
        | row <- rows
        , not (isFallback (headPattern (rowPatterns row)))
        ]

fallbackBranch :: Expression -> Set.Set Identifier -> [Identifier] -> Identifier -> [([Pattern], [GuardedRhs], [Statement])] -> [CaseBranch]
fallbackBranch fallback bound args scrutinee rows
    | any (isFallback . headPattern . rowPatterns) rows =
        [ CaseBranch
            PatWild
            [ GuardedRhs []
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

makeBranch :: Expression -> Set.Set Identifier -> Identifier -> [Identifier] -> [([Pattern], [GuardedRhs], [Statement])] -> Pattern -> CaseBranch
makeBranch fallback bound scrutinee args rows pattern =
    let childArgs = constructorArguments scrutinee args rows pattern
        branchPat = branchShape pattern childArgs
        branchRows =
            [ (rest, rhss, wheres)
            | row <- rows
            , Just (rest, rhss, wheres) <- [specialize pattern childArgs row scrutinee]
            ]
     in CaseBranch branchPat [GuardedRhs [] (compileMatrixWithBound fallback (foldr Set.insert bound childArgs) (childArgs ++ args) branchRows)] []

constructorArguments :: Identifier -> [Identifier] -> [([Pattern], [GuardedRhs], [Statement])] -> Pattern -> [Identifier]
constructorArguments scrutinee args rows (PatCon _ patterns) =
    allocateArgs (Set.insert scrutinee (Set.unions (Set.fromList args : map rowNames rows))) 0 (length patterns)
constructorArguments _ _ _ _ = []

allocateArgs :: Set.Set Identifier -> Int -> Int -> [Identifier]
allocateArgs used index count
    | index >= count = []
    | otherwise =
        let name = freshIdentifier (Identifier ("_pat" <> Text.pack (show index))) used
         in name : allocateArgs (Set.insert name used) (index + 1) count

rowNames :: ([Pattern], [GuardedRhs], [Statement]) -> Set.Set Identifier
rowNames (patterns, rhss, wheres) =
    Set.unions
        ( Set.fromList (concatMap patternBindings patterns)
            : map freeVariablesRhs rhss
                ++ map freeVariablesStmt wheres
        )

freeVariablesRhs :: GuardedRhs -> Set.Set Identifier
freeVariablesRhs (GuardedRhs guards body) =
    Set.unions (freeVariables body : map freeVariablesGuard guards)

freeVariablesGuard :: Guard -> Set.Set Identifier
freeVariablesGuard (BoolGuard expression) = freeVariables expression
freeVariablesGuard (PatGuard pat expression) =
    Set.union (freeVariables expression) (Set.fromList (patternBindings pat))

freeVariablesStmt :: Statement -> Set.Set Identifier
freeVariablesStmt statement = case statement of
    Definition _ _ _ body -> freeVariables body
    FunctionDefinition _ _ _ clauses ->
        Set.unions [Set.unions (map freeVariablesRhs (clauseRhss clause)) | clause <- clauses]
    FunctionClause clause -> Set.unions (map freeVariablesRhs (clauseRhss clause))
    _ -> Set.empty

branchShape :: Pattern -> [Identifier] -> Pattern
branchShape (PatCon constructor _) names = PatCon constructor (map PatVar names)
branchShape pattern _ = pattern



compileRows :: Set.Set Identifier -> [([GuardedRhs], [Statement])] -> Expression -> Expression
compileRows _ [] fallback = fallback
compileRows bound ((rhss, wheres) : rest) fallback =
    let bound' = foldr Set.insert bound (concatMap statementBindings wheres)
     in wrapWhere wheres (compileRhss bound' rhss (compileRows bound rest fallback))

compileRhss :: Set.Set Identifier -> [GuardedRhs] -> Expression -> Expression
compileRhss _ [] fallback = fallback
compileRhss bound (GuardedRhs guards body : rest) fallback =
    compileGuards bound guards body (compileRhss bound rest fallback)

compileGuards :: Set.Set Identifier -> [Guard] -> Expression -> Expression -> Expression
compileGuards _ [] body _ = body
compileGuards bound (BoolGuard condition : guards) body fallback
    | isAlwaysTrueGuard bound condition = compileGuards bound guards body fallback
    | otherwise =
        Case condition Nothing
            [ CaseBranch (PatCon (Identifier "True") []) [GuardedRhs [] (compileGuards bound guards body fallback)] []
            , CaseBranch (PatCon (Identifier "False") []) [GuardedRhs [] fallback] []
            ]
compileGuards bound (PatGuard pat expression : guards) body fallback =
    let bound' = foldr Set.insert bound (patternBindings pat)
     in Case expression Nothing
            [ CaseBranch pat [GuardedRhs [] (compileGuards bound' guards body fallback)] []
            , CaseBranch PatWild [GuardedRhs [] fallback] []
            ]

isAlwaysTrueGuard :: Set.Set Identifier -> Expression -> Bool
isAlwaysTrueGuard bound (Located _ inner) = isAlwaysTrueGuard bound inner
isAlwaysTrueGuard bound (Variable ident@(Identifier name)) =
    Set.notMember ident bound && (name == "otherwise" || name == "True")
isAlwaysTrueGuard _ _ = False

wrapWhere :: [Statement] -> Expression -> Expression
wrapWhere [] body = body
wrapWhere wheres body =
    Case (Literal (LitInt 0)) Nothing [CaseBranch PatWild [GuardedRhs [] body] wheres]

patternShape :: Pattern -> Pattern
patternShape (PatAs _ pat) = patternShape pat
patternShape (PatCon constructor patterns) = PatCon constructor (replicate (length patterns) PatWild)
patternShape pattern = pattern

patternChildren :: Pattern -> [Pattern]
patternChildren (PatCon _ patterns) = patterns
patternChildren _ = []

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
    specializeHead (PatVar name) remaining currentRhss currentWheres =
        Just
            ( replicate (length childArgs) PatWild ++ remaining
            , map (substituteRhs name scrutinee) currentRhss
            , map (substituteStmt name scrutinee) currentWheres
            )
    specializeHead candidatePattern remaining currentRhss currentWheres
        | sameShape wanted candidatePattern = Just (patternChildren candidatePattern ++ remaining, currentRhss, currentWheres)
        | otherwise = Nothing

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
substInto _ _ rhss wheres = (rhss, wheres)

substituteRhs :: Identifier -> Identifier -> GuardedRhs -> GuardedRhs
substituteRhs variable scrutinee (GuardedRhs guards body) =
    let (updatedGuards, shadowed) = substituteGuards variable scrutinee guards
        updatedBody = if shadowed then body else substitute variable (Variable scrutinee) body
     in GuardedRhs updatedGuards updatedBody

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

substituteClause :: Identifier -> Identifier -> Clause -> Clause
substituteClause variable scrutinee (Clause name patterns rhss wheres)
    | variable `elem` concatMap patternBindings patterns = Clause name patterns rhss wheres
    | otherwise =
        Clause name patterns (map (substituteRhs variable scrutinee) rhss) (map (substituteStmt variable scrutinee) wheres)

rowPatterns :: ([Pattern], [GuardedRhs], [Statement]) -> [Pattern]
rowPatterns (patterns, _, _) = patterns

headPattern :: [Pattern] -> Pattern
headPattern [] = PatWild
headPattern (pattern : _) = pattern

dropFirstPattern :: [Pattern] -> [Pattern]
dropFirstPattern [] = []
dropFirstPattern (_ : patterns) = patterns

isVariablePattern :: Pattern -> Bool
isVariablePattern (PatVar _) = True
isVariablePattern PatWild = True
isVariablePattern (PatAs _ p) = isVariablePattern p
isVariablePattern _ = False

isFallback :: Pattern -> Bool
isFallback (PatVar _) = True
isFallback PatWild = True
isFallback (PatAs _ p) = isFallback p
isFallback _ = False

sameShape :: Pattern -> Pattern -> Bool
sameShape (PatCon a _) (PatCon b _) = a == b
sameShape (PatLit a) (PatLit b) = a == b
sameShape _ _ = False
