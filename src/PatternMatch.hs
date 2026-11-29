{-# LANGUAGE OverloadedStrings #-}
module PatternMatch (compileClauses) where

import AST (CaseBranch (..), Clause (..), Expression (..), Guard (..), GuardedRhs (..), Identifier (..), Literal (..), Pattern (..), Statement (..), Visibility (..))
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
    foldr (\(visibility, name, maybeTy) body -> Lambda visibility name maybeTy body)
        (compileMatrix args (map clauseRow clauses))
        (clauseBinders maybeType args)
  where
    arity = maximum (0 : map (length . clausePats) clauses)
    implicitBinderNames = case maybeType of
        Just ty -> Set.fromList [n | (vis, n, _) <- piBinders ty, vis /= Explicit]
        Nothing -> Set.empty
    args = pickArgNames implicitBinderNames 0

    pickArgNames _ i | i >= arity = []
    pickArgNames used i =
        let cand = inferNameAt i
            chosen = if isSafeArgName used i cand then cand else freshArgName used i
         in chosen : pickArgNames (Set.insert chosen used) (i + 1)

    freshArgName used i =
        freshIdentifier (Identifier ("_arg" <> Text.pack (show i))) (Set.union implicitBinderNames used)

    isSafeArgName used i cand
        | Set.member cand used = False
        | any (boundInOtherCol i cand) clauses = False
        | any (freeWithoutCol i cand) clauses = False
        | otherwise = True

    boundInOtherCol i cand (Clause _ pats _ _) =
        any (\(j, p) -> j /= i && elem cand (patternBindings p)) (zip [0 ..] pats)

    freeWithoutCol i cand (Clause _ pats rhss wheres) =
        let boundAtI = elem cand (patternBindings (patternAt i pats))
            bodyFree = Set.unions (map freeInRhs rhss ++ map freeInStmt wheres)
         in not boundAtI && Set.member cand bodyFree

    freeInRhs (GuardedRhs guards body) = goGuards guards
      where
        goGuards [] = freeVariables body
        goGuards (BoolGuard e : gs) = Set.union (freeVariables e) (goGuards gs)
        goGuards (PatGuard p e : gs) =
            Set.union (freeVariables e) (foldr Set.delete (goGuards gs) (patternBindings p))

    freeInStmt (TypeSignature _ ty) = freeVariables ty
    freeInStmt (Definition _ _ mty e) = Set.union (maybe Set.empty freeVariables mty) (freeVariables e)
    freeInStmt (FunctionDefinition _ _ mty cs) =
        Set.unions (maybe Set.empty freeVariables mty : map freeInSubClause cs)
      where
        freeInSubClause (Clause _ ps rs ws) =
            foldr Set.delete (Set.unions (map freeInRhs rs ++ map freeInStmt ws)) (concatMap patternBindings ps)
    freeInStmt (Evaluation e) = freeVariables e
    freeInStmt _ = Set.empty

    clauseRow c =
        ( map normalizePattern (clausePats c)
        , clauseGuards c
        , clauseWheres c
        )
    clauseGuards (Clause _ _ rhss _) = rhss
    clauseWheres (Clause _ _ _ wheres) = wheres

    piBinders (Located _ e) = piBinders e
    piBinders (Pi visibility parameter domain codomain) =
        (visibility, parameter, domain) : piBinders codomain
    piBinders _ = []

    clauseBinders (Just ty) explicitArgs = assignExplicit explicitArgs (piBinders ty)
    clauseBinders Nothing explicitArgs = [(Explicit, arg, Nothing) | arg <- explicitArgs]

    assignExplicit remaining [] =
        [(Explicit, arg, Nothing) | arg <- remaining]
    assignExplicit remaining ((visibility, name, domain) : rest)
        | visibility == Explicit =
            case remaining of
                arg : more ->
                    let rest' = if arg == name then rest else substTelescope name arg rest
                     in (Explicit, arg, Just domain) : assignExplicit more rest'
                [] -> []
        | otherwise = (visibility, name, Just domain) : assignExplicit remaining rest

    substTelescope _ _ [] = []
    substTelescope old new ((v, n, dom) : rest) =
        let dom' = substitute old (Variable new) dom
            rest' = if n == old then rest else substTelescope old new rest
         in (v, n, dom') : rest'

    inferNameAt i =
        case [v | c <- clauses, PatVar v <- [patternAt i (clausePats c)]] of
            v : _ -> v
            [] -> Identifier ("_arg" <> Text.pack (show i))

    patternAt i ps = if i < length ps then ps !! i else PatWild

    normalizePattern (PatList []) = PatCon (Identifier "[]") []
    normalizePattern (PatList (p : ps)) =
        PatCon (Identifier ":") [normalizePattern p, normalizePattern (PatList ps)]
    normalizePattern (PatTuple []) = PatCon (Identifier "Unit") []
    normalizePattern (PatTuple [p]) = normalizePattern p
    normalizePattern (PatTuple (p : ps)) =
        PatCon (Identifier "Pair") [normalizePattern p, normalizePattern (PatTuple ps)]
    normalizePattern (PatAs n p) = PatAs n (normalizePattern p)
    normalizePattern (PatLit (LitString s)) = stringPattern s
    normalizePattern (PatCon n ps) = PatCon n (map normalizePattern ps)
    normalizePattern p = p

    stringPattern s = case Text.uncons s of
        Nothing -> PatCon (Identifier "[]") []
        Just (c, rest) ->
            PatCon (Identifier ":") [PatLit (LitChar c), stringPattern rest]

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
    compileRows [ (rhss, wheres) | (_, rhss, wheres) <- rows ] (Hole Nothing)
  where
    compileRows [] fallback = fallback
    compileRows ((rhss, wheres) : rest) fallback =
        let body = compileRhss rhss (compileRows rest fallback)
         in wrapWhere wheres body

    compileRhss [] fallback = fallback
    compileRhss (GuardedRhs guards body : rest) fallback =
        compileGuards guards body (compileRhss rest fallback)

    compileGuards [] body _fallback = body
    compileGuards (BoolGuard cond : guards) body fallback =
        Case cond Nothing
            [ CaseBranch (PatCon (Identifier "True") []) [GuardedRhs [] (compileGuards guards body fallback)] []
            , CaseBranch (PatCon (Identifier "False") []) [GuardedRhs [] fallback] []
            ]
    compileGuards (PatGuard pat expr : guards) body fallback =
        Case expr Nothing
            [ CaseBranch pat [GuardedRhs [] (compileGuards guards body fallback)] []
            , CaseBranch PatWild [GuardedRhs [] fallback] []
            ]

    wrapWhere [] body = body
    wrapWhere (Definition _ name ty definition : statements) body =
        Let name ty definition (wrapWhere statements body)
    wrapWhere (FunctionDefinition _ name ty clauses : statements) body =
        Let name ty (compileClauses ty clauses) (wrapWhere statements body)
    wrapWhere (FunctionClause clause : statements) body =
        let name = clauseName clause
         in Let name Nothing (compileClauses Nothing [clause]) (wrapWhere statements body)
    wrapWhere (_ : statements) body = wrapWhere statements body

compileMatrix (arg : args) rows
    | all (isVariablePattern . headPattern . rowPatterns) rows =
        compileMatrix
            args
            [ (drop1 ps, rhss', wheres')
            | (ps, rhss, wheres) <- rows
            , let (rhss', wheres') = substInto arg (headPattern ps) rhss wheres
            ]
    | otherwise =
        Case (Variable arg) Nothing (branches ++ fallbackBranch)
  where
    rowPatterns (ps, _, _) = ps
    headPattern [] = PatWild
    headPattern (p : _) = p

    drop1 [] = []
    drop1 (_ : ps) = ps

    -- Substitute the scrutinee for the head pattern variable across all
    -- guards, bodies, and where statements of the row.
    substInto scrutinee pat rhss wheres =
        case pat of
            PatVar v ->
                ( map (substRhs v scrutinee) rhss
                , map (substStmt v scrutinee) wheres
                )
            PatAs v inner ->
                let (rhss', wheres') = substInto scrutinee inner rhss wheres
                 in ( map (substRhs v scrutinee) rhss'
                    , map (substStmt v scrutinee) wheres'
                    )
            PatWild -> (rhss, wheres)
            _ -> (rhss, wheres)

    substRhs v s (GuardedRhs guards body) =
        let (guards', shadowed) = substGuards v s guards
            body' = if shadowed then body else substitute v (Variable s) body
         in GuardedRhs guards' body'

    substGuards _ _ [] = ([], False)
    substGuards v s (BoolGuard cond : gs) =
        let (gs', shadowed) = substGuards v s gs
         in (BoolGuard (substitute v (Variable s) cond) : gs', shadowed)
    substGuards v s (PatGuard p e : gs) =
        let e' = substitute v (Variable s) e
         in if elem v (patternBindings p)
                then (PatGuard p e' : gs, True)
                else
                    let (gs', shadowed) = substGuards v s gs
                     in (PatGuard p e' : gs', shadowed)

    substStmt v s stmt = case stmt of
        TypeSignature name ty ->
            TypeSignature name (substitute v (Variable s) ty)
        Definition partial name ty definition ->
            Definition partial name (fmap (substitute v (Variable s)) ty) (substitute v (Variable s) definition)
        FunctionDefinition partial name ty subClauses ->
            FunctionDefinition partial name (fmap (substitute v (Variable s)) ty) (map (substClause v s) subClauses)
        FunctionClause clause ->
            FunctionClause (substClause v s clause)
        Evaluation expr ->
            Evaluation (substitute v (Variable s) expr)
        other -> other

    substClause v s (Clause cname cpats crhss cwheres)
        | elem v (concatMap patternBindings cpats) = Clause cname cpats crhss cwheres
        | otherwise = Clause cname cpats (map (substRhs v s) crhss) (map (substStmt v s) cwheres)

    -- Constructor dispatch
    headPatterns = map (headPattern . rowPatterns) rows
    explicitPatterns = unique [shape p | p <- headPatterns, not (isFallback p)]

    shape (PatAs _ p) = shape p
    shape (PatCon con ps) = PatCon con (replicate (length ps) PatWild)
    shape p = p

    branches = map makeBranch explicitPatterns

    makeBranch p =
        let childArgs = constructorArguments p
            pat = branchShape p childArgs
            branchRows =
                [ (rest, rhss', wheres')
                | (ps, rhss, wheres) <- rows
                , Just (rest, rhss', wheres') <-
                    [specialize p childArgs (ps, rhss, wheres) arg]
                ]
         in CaseBranch pat [GuardedRhs [] (compileMatrix (childArgs ++ args) branchRows)] []

    -- specialize returns the remaining patterns plus guards/wheres with the
    -- pattern-children and fallback/as-pattern substitutions applied.
    specialize wanted childArgs (ps, rhss, wheres) scrutinee = case ps of
        [] -> Nothing
        p : rest -> go p rest rhss wheres
      where
        go (PatAs v inner) rest rs ws =
            go inner rest (map (substRhs v scrutinee) rs) (map (substStmt v scrutinee) ws)
        go PatWild rest rs ws =
            Just (replicate (length childArgs) PatWild ++ rest, rs, ws)
        go (PatVar v) rest rs ws =
            Just
                ( replicate (length childArgs) PatWild ++ rest
                , map (substRhs v scrutinee) rs
                , map (substStmt v scrutinee) ws
                )
        go pat rest rs ws
            | sameShape wanted pat = Just (patternChildren pat ++ rest, rs, ws)
            | otherwise = Nothing

    fallbackBranch =
        if any (isFallback . headPattern . rowPatterns) rows
            then
                [ CaseBranch
                    PatWild
                    [ GuardedRhs
                        []
                        ( compileMatrix
                            args
                            [ (drop1 ps, rhss', wheres')
                            | (ps, rhss, wheres) <- rows
                            , isFallback (headPattern ps)
                            , let (rhss', wheres') =
                                    substInto arg (headPattern ps) rhss wheres
                            ]
                        )
                    ]
                    []
                ]
            else []

    constructorArguments (PatCon _ ps) =
        allocateArgs (Set.unions (Set.fromList args : map rowNames rows)) 0 (length ps)
    constructorArguments _ = []

    allocateArgs used i count
        | i >= count = []
        | otherwise =
            let name = freshIdentifier (Identifier ("_pat" <> Text.pack (show i))) used
             in name : allocateArgs (Set.insert name used) (i + 1) count

    rowNames (patterns, rhss, wheres) =
        Set.unions
            ( Set.fromList (concatMap patternBindings patterns)
                : map freeVariablesRhs rhss
                    ++ map freeVariablesStmt wheres
            )

    freeVariablesRhs (GuardedRhs guards body) =
        Set.unions (freeVariables body : map freeVariablesGuard guards)
    freeVariablesGuard (BoolGuard expression) = freeVariables expression
    freeVariablesGuard (PatGuard pat expression) =
        Set.union (freeVariables expression) (Set.fromList (patternBindings pat))
    freeVariablesStmt statement = case statement of
        Definition _ _ _ body -> freeVariables body
        FunctionDefinition _ _ _ clauses -> Set.unions [Set.unions (map freeVariablesRhs (clauseRhss clause)) | clause <- clauses]
        FunctionClause clause -> Set.unions (map freeVariablesRhs (clauseRhss clause))
        _ -> Set.empty
    branchShape (PatCon con _) names = PatCon con (map PatVar names)
    branchShape pattern _ = pattern

    patternChildren (PatCon _ ps) = ps
    patternChildren _ = []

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

unique :: Eq a => [a] -> [a]
unique [] = []
unique (x : xs) = x : unique (filter (/= x) xs)
