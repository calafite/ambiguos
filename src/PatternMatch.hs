{-# LANGUAGE OverloadedStrings #-}
module PatternMatch (compileClauses) where

import AST (CaseBranch (..), Clause (..), Expression (..), Guard (..), GuardedRhs (..), Identifier (..), Literal (..), Pattern (..), Statement (..), Visibility (..))
import Data.List (nub)
import qualified Data.Set as Set
import Substitution (freeVariables, freshIdentifier, patternBindings, substitute)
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
assignExplicit remaining ((visibility, name, domain) : rest)
    | visibility == Explicit =
        case remaining of
            arg : more ->
                let rest' = if arg == name then rest else substTelescope name arg rest
                 in (Explicit, arg, Just domain) : assignExplicit more rest'
            [] -> []
    | otherwise = (visibility, name, Just domain) : assignExplicit remaining rest

substTelescope ::
    Identifier ->
    Identifier ->
    [(Visibility, Identifier, Expression)] ->
    [(Visibility, Identifier, Expression)]
substTelescope _ _ [] = []
substTelescope old new ((visibility, name, domain) : rest) =
    let updatedDomain = substitute old (Variable new) domain
        updatedRest = if name == old then rest else substTelescope old new rest
     in (visibility, name, updatedDomain) : updatedRest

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
compileMatrix _ [] = Hole Nothing
compileMatrix [] rows =
    compileRows [(rhss, wheres) | (_, rhss, wheres) <- rows] (Hole Nothing)

compileMatrix (arg : args) rows
    | all (isVariablePattern . headPattern . rowPatterns) rows =
        compileMatrix
            args
            [ (dropFirstPattern ps, rhss', wheres')
            | (ps, rhss, wheres) <- rows
            , let (rhss', wheres') = substInto arg (headPattern ps) rhss wheres
            ]
    | otherwise =
        Case (Variable arg) Nothing
            (map (makeBranch arg args rows) (constructorPatterns rows) ++ fallbackBranch args arg rows)

constructorPatterns :: [([Pattern], [GuardedRhs], [Statement])] -> [Pattern]
constructorPatterns rows =
    nub
        [ patternShape (headPattern (rowPatterns row))
        | row <- rows
        , not (isFallback (headPattern (rowPatterns row)))
        ]

fallbackBranch :: [Identifier] -> Identifier -> [([Pattern], [GuardedRhs], [Statement])] -> [CaseBranch]
fallbackBranch args scrutinee rows
    | any (isFallback . headPattern . rowPatterns) rows =
        [ CaseBranch
            PatWild
            [ GuardedRhs []
                ( compileMatrix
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

makeBranch :: Identifier -> [Identifier] -> [([Pattern], [GuardedRhs], [Statement])] -> Pattern -> CaseBranch
makeBranch scrutinee args rows pattern =
    let childArgs = constructorArguments args rows pattern
        branchPat = branchShape pattern childArgs
        branchRows =
            [ (rest, rhss, wheres)
            | row <- rows
            , Just (rest, rhss, wheres) <- [specialize pattern childArgs row scrutinee]
            ]
     in CaseBranch branchPat [GuardedRhs [] (compileMatrix (childArgs ++ args) branchRows)] []

constructorArguments :: [Identifier] -> [([Pattern], [GuardedRhs], [Statement])] -> Pattern -> [Identifier]
constructorArguments args rows (PatCon _ patterns) =
    allocateArgs (Set.unions (Set.fromList args : map rowNames rows)) 0 (length patterns)
constructorArguments _ _ _ = []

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



compileRows :: [([GuardedRhs], [Statement])] -> Expression -> Expression
compileRows [] fallback = fallback
compileRows ((rhss, wheres) : rest) fallback =
    wrapWhere wheres (compileRhss rhss (compileRows rest fallback))

compileRhss :: [GuardedRhs] -> Expression -> Expression
compileRhss [] fallback = fallback
compileRhss (GuardedRhs guards body : rest) fallback =
    compileGuards guards body (compileRhss rest fallback)

compileGuards :: [Guard] -> Expression -> Expression -> Expression
compileGuards [] body _ = body
compileGuards (BoolGuard condition : guards) body fallback
    | isAlwaysTrueGuard condition = compileGuards guards body fallback
    | otherwise =
        Case condition Nothing
            [ CaseBranch (PatCon (Identifier "True") []) [GuardedRhs [] (compileGuards guards body fallback)] []
            , CaseBranch (PatCon (Identifier "False") []) [GuardedRhs [] fallback] []
            ]
compileGuards (PatGuard pat expression : guards) body fallback =
    Case expression Nothing
        [ CaseBranch pat [GuardedRhs [] (compileGuards guards body fallback)] []
        , CaseBranch PatWild [GuardedRhs [] fallback] []
        ]

isAlwaysTrueGuard :: Expression -> Bool
isAlwaysTrueGuard (Located _ inner) = isAlwaysTrueGuard inner
isAlwaysTrueGuard (Variable (Identifier name)) = name == "otherwise" || name == "True"
isAlwaysTrueGuard _ = False

wrapWhere :: [Statement] -> Expression -> Expression
wrapWhere [] body = body
wrapWhere (Definition _ name ty definition : statements) body =
    Let name ty definition (wrapWhere statements body)
wrapWhere (FunctionDefinition _ name ty clauses : statements) body =
    Let name ty (compileClauses ty clauses) (wrapWhere statements body)
wrapWhere (FunctionClause clause : statements) body =
    Let (clauseName clause) Nothing (compileClauses Nothing [clause]) (wrapWhere statements body)
wrapWhere (_ : statements) body = wrapWhere statements body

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
