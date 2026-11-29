{-# LANGUAGE OverloadedStrings #-}

module Substitution (
    freeVariables,
    freshIdentifier,
    patternBindings,
    statementBindings,
    substitute,
    alphaEquivalent,
) where

import AST (CaseBranch (..), Clause (..), Expression (..), Guard (..), GuardedRhs (..), Identifier (..), Literal (..), Pattern (..), Statement (..))
import Data.Set (Set)
import qualified Data.Set as Set
import qualified Data.Text as Text

freeVariables :: Expression -> Set Identifier
freeVariables expression = case expression of
    Variable identifier -> Set.singleton identifier
    Universe _ -> Set.empty
    Identity -> Set.empty
    Reflexivity -> Set.empty
    J -> Set.empty
    VoidType -> Set.empty
    Abort -> Set.empty
    Hole _ -> Set.empty
    MetaVar _ -> Set.empty
    Located _ e -> freeVariables e
    Projection term _ -> freeVariables term
    RecordLiteral _ fields -> Set.unions (map (freeVariables . snd) fields)
    Tuple elements -> Set.unions (map freeVariables elements)
    Literal _ -> Set.empty
    PrimType _ -> Set.empty
    PrimOp _ -> Set.empty
    Case target (Just (mv, mtype)) branches ->
        let targetVars = freeVariables target
            motiveVars = Set.delete mv (freeVariables mtype)
         in Set.unions (targetVars : motiveVars : map branchFreeVars branches)
    Case target Nothing branches ->
        let targetVars = freeVariables target
         in Set.unions (targetVars : map branchFreeVars branches)
    Let param maybeParamType defExpr body ->
        let typeFreeVars = maybe Set.empty freeVariables maybeParamType
            defFreeVars = freeVariables defExpr
            bodyFreeVars = Set.delete param (freeVariables body)
         in Set.unions [typeFreeVars, defFreeVars, bodyFreeVars]
    Lambda _ parameter maybeParameterType body ->
        let typeFreeVariables = case maybeParameterType of
                Just parameterType -> freeVariables parameterType
                Nothing -> Set.empty
            bodyFreeVariables = Set.delete parameter (freeVariables body)
         in Set.union typeFreeVariables bodyFreeVariables
    Application _ function argument ->
        Set.union (freeVariables function) (freeVariables argument)
    Pi _ parameter domain codomain ->
        Set.union (freeVariables domain) (Set.delete parameter (freeVariables codomain))
    Annotation term annotationType ->
        Set.union (freeVariables term) (freeVariables annotationType)

branchFreeVars :: CaseBranch -> Set Identifier
branchFreeVars (CaseBranch pat rhss wheres) =
    let localNames = Set.fromList (concatMap statementBindings wheres)
        bodyAndWhereVars = Set.unions (map freeVariablesRhs rhss ++ map freeVariablesStmt wheres)
     in foldr Set.delete (Set.difference bodyAndWhereVars localNames) (patternBindings pat)

freeVariablesStmt :: Statement -> Set Identifier
freeVariablesStmt (TypeSignature _ ty) = freeVariables ty
freeVariablesStmt (Definition _ _ mty expr) =
    Set.union (maybe Set.empty freeVariables mty) (freeVariables expr)
freeVariablesStmt (FunctionDefinition _ _ mty clauses) =
    Set.unions (maybe Set.empty freeVariables mty : map freeVariablesClause clauses)
  where
    freeVariablesClause (Clause _ pats rhss wheres) =
        let bodyVars = Set.unions (map freeVariablesRhs rhss ++ map freeVariablesStmt wheres)
         in foldr Set.delete bodyVars (concatMap patternBindings pats)
freeVariablesStmt (Evaluation expr) = freeVariables expr
freeVariablesStmt _ = Set.empty

statementBindings :: Statement -> [Identifier]
statementBindings (Definition _ name _ _) = [name]
statementBindings (FunctionDefinition _ name _ _) = [name]
statementBindings (FunctionClause (Clause name _ _ _)) = [name]
statementBindings _ = []

freeVariablesRhs :: GuardedRhs -> Set Identifier
freeVariablesRhs (GuardedRhs guards body) = go guards
  where
    go [] = freeVariables body
    go (BoolGuard expr : gs) = Set.union (freeVariables expr) (go gs)
    go (PatGuard pat expr : gs) =
        Set.union (freeVariables expr) (foldr Set.delete (go gs) (patternBindings pat))

freshIdentifier :: Identifier -> Set Identifier -> Identifier
freshIdentifier (Identifier baseName) usedIdentifiers =
    findUnused candidateIdentifiers
  where
    candidateIdentifiers =
        Identifier baseName
            : [ Identifier (baseName <> Text.pack (show index))
              | index <- [(1 :: Integer) ..]
              ]

    findUnused (candidate : remaining)
        | Set.notMember candidate usedIdentifiers = candidate
        | otherwise = findUnused remaining
    findUnused [] = Identifier (baseName <> "_fresh")

patternBindings :: Pattern -> [Identifier]
patternBindings (PatVar v) = [v]
patternBindings PatWild = []
patternBindings (PatAs v p) = v : patternBindings p
patternBindings (PatLit _) = []
patternBindings (PatCon _ ps) = concatMap patternBindings ps
patternBindings (PatTuple ps) = concatMap patternBindings ps
patternBindings (PatList ps) = concatMap patternBindings ps

alphaPattern :: Pattern -> Pattern -> Bool
alphaPattern p1 p2 =
    shape p1 p2 && length vs1 == length vs2
  where
    vs1 = patternBindings p1
    vs2 = patternBindings p2
    shape (PatVar _) (PatVar _) = True
    shape PatWild PatWild = True
    shape (PatAs _ x) (PatAs _ y) = shape x y
    shape (PatLit x) (PatLit y) = x == y
    shape (PatCon c xs) (PatCon d ys) = c == d && length xs == length ys && and (zipWith shapeOnly xs ys)
    shape (PatTuple xs) (PatTuple ys) = length xs == length ys && and (zipWith shapeOnly xs ys)
    shape (PatList xs) (PatList ys) = length xs == length ys && and (zipWith shapeOnly xs ys)
    shape _ _ = False
    shapeOnly (PatVar _) (PatVar _) = True
    shapeOnly PatWild PatWild = True
    shapeOnly (PatAs _ x) (PatAs _ y) = shapeOnly x y
    shapeOnly (PatLit x) (PatLit y) = x == y
    shapeOnly (PatCon c xs) (PatCon d ys) = c == d && length xs == length ys && and (zipWith shapeOnly xs ys)
    shapeOnly (PatTuple xs) (PatTuple ys) = length xs == length ys && and (zipWith shapeOnly xs ys)
    shapeOnly (PatList xs) (PatList ys) = length xs == length ys && and (zipWith shapeOnly xs ys)
    shapeOnly _ _ = False

substitute :: Identifier -> Expression -> Expression -> Expression
substitute targetVariable replacementExpression sourceExpression =
    case sourceExpression of
        Variable identifier
            | identifier == targetVariable -> replacementExpression
            | otherwise -> Variable identifier
        Universe n -> Universe n
        Identity -> Identity
        Reflexivity -> Reflexivity
        J -> J
        VoidType -> VoidType
        Abort -> Abort
        Projection term field -> Projection (substitute targetVariable replacementExpression term) field
        RecordLiteral name fields -> RecordLiteral name [(f, substitute targetVariable replacementExpression e) | (f, e) <- fields]
        Tuple elements -> Tuple (map (substitute targetVariable replacementExpression) elements)
        Literal literal -> Literal literal
        PrimType primitiveType -> PrimType primitiveType
        PrimOp operation -> PrimOp operation
        Hole h -> Hole h
        MetaVar i -> MetaVar i
        Located sp e -> Located sp (substitute targetVariable replacementExpression e)
        Case target mMotive branches ->
            Case
                (substitute targetVariable replacementExpression target)
                (fmap (\(mv, mt) -> (mv, substitute targetVariable replacementExpression mt)) mMotive)
                (map (substituteBranch targetVariable replacementExpression) branches)
        Let param maybeParamType defExpr body ->
            let substType = fmap (substitute targetVariable replacementExpression) maybeParamType
                substDef = substitute targetVariable replacementExpression defExpr
                typeFreeVars = maybe Set.empty freeVariables maybeParamType
             in if param == targetVariable
                    then Let param substType substDef body
                    else
                        if Set.member param replacementFreeVariables
                            then
                                let freshParam =
                                        freshIdentifier
                                            param
                                            ( Set.unions
                                                [ replacementFreeVariables
                                                , freeVariables body
                                                , typeFreeVars
                                                , Set.singleton targetVariable
                                                ]
                                            )
                                    renamedBody = substitute param (Variable freshParam) body
                                 in Let freshParam substType substDef (substitute targetVariable replacementExpression renamedBody)
                            else Let param substType substDef (substitute targetVariable replacementExpression body)
        Application vis function argument ->
            Application vis (substitute targetVariable replacementExpression function) (substitute targetVariable replacementExpression argument)
        Annotation term annotationType ->
            Annotation (substitute targetVariable replacementExpression term) (substitute targetVariable replacementExpression annotationType)
        Lambda vis parameter maybeParameterType body ->
            let substitutedType = fmap (substitute targetVariable replacementExpression) maybeParameterType
                typeFreeVariables = case maybeParameterType of
                    Just parameterType -> freeVariables parameterType
                    Nothing -> Set.empty
             in if parameter == targetVariable
                    then Lambda vis parameter substitutedType body
                    else
                        if Set.member parameter replacementFreeVariables
                            then
                                let freshParameter =
                                        freshIdentifier
                                            parameter
                                            ( Set.unions
                                                [ replacementFreeVariables
                                                , freeVariables body
                                                , typeFreeVariables
                                                , Set.singleton targetVariable
                                                ]
                                            )
                                    renamedBody = substitute parameter (Variable freshParameter) body
                                 in Lambda vis freshParameter substitutedType (substitute targetVariable replacementExpression renamedBody)
                            else Lambda vis parameter substitutedType (substitute targetVariable replacementExpression body)
        Pi vis parameter domain codomain ->
            let substitutedDomain = substitute targetVariable replacementExpression domain
             in if parameter == targetVariable
                    then Pi vis parameter substitutedDomain codomain
                    else
                        if Set.member parameter replacementFreeVariables
                            then
                                let freshParameter =
                                        freshIdentifier
                                            parameter
                                            ( Set.unions
                                                [ replacementFreeVariables
                                                , freeVariables codomain
                                                , Set.singleton targetVariable
                                                ]
                                            )
                                    renamedCodomain = substitute parameter (Variable freshParameter) codomain
                                 in Pi vis freshParameter substitutedDomain (substitute targetVariable replacementExpression renamedCodomain)
                            else Pi vis parameter substitutedDomain (substitute targetVariable replacementExpression codomain)
  where
    replacementFreeVariables = freeVariables replacementExpression

substituteBranch :: Identifier -> Expression -> CaseBranch -> CaseBranch
substituteBranch target replacement (CaseBranch pat rhss wheres)
    | target `elem` patternBindings pat = CaseBranch pat rhss wheres
    | otherwise =
        let collisions = filter (`Set.member` replacementFreeVariables) (unique (patternBindings pat))
            (_, pat', rhss', wheres') = foldl renameOne (used, pat, rhss, wheres) collisions
         in CaseBranch pat'
                (map (substituteRhs target replacement) rhss')
                (map (substituteStmt target replacement) wheres')
  where
    replacementFreeVariables = freeVariables replacement
    used =
        Set.unions
            ( replacementFreeVariables
                : Set.singleton target
                : Set.fromList (patternBindings pat)
                : Set.fromList (concatMap statementBindings wheres)
                : map freeVariablesRhs rhss
                ++ map freeVariablesStmt wheres
            )
    renameOne (currentUsed, currentPat, currentRhss, currentWheres) name =
        let fresh = freshIdentifier name currentUsed
         in ( Set.insert fresh currentUsed
            , renamePattern name fresh currentPat
            , map (substituteRhs name (Variable fresh)) currentRhss
            , map (substituteStmt name (Variable fresh)) currentWheres
            )

substituteRhs :: Identifier -> Expression -> GuardedRhs -> GuardedRhs
substituteRhs target replacement (GuardedRhs guards body) = go guards body
  where
    replacementFreeVariables = freeVariables replacement
    go [] rhsBody = GuardedRhs [] (substitute target replacement rhsBody)
    go (BoolGuard expr : rest) rhsBody =
        let GuardedRhs rest' body' = go rest rhsBody
         in GuardedRhs (BoolGuard (substitute target replacement expr) : rest') body'
    go (PatGuard pat expr : rest) rhsBody =
        let expr' = substitute target replacement expr
         in if target `elem` patternBindings pat
                then GuardedRhs (PatGuard pat expr' : rest) rhsBody
                else
                    let collisions = filter (`Set.member` replacementFreeVariables) (unique (patternBindings pat))
                        (pat', rest', rhsBody') = foldl renameOne (pat, rest, rhsBody) collisions
                        GuardedRhs rest'' body'' = go rest' rhsBody'
                     in GuardedRhs (PatGuard pat' expr' : rest'') body''
    renameOne (currentPat, laterGuards, rhsBody) name =
        let used =
                Set.unions
                    [ replacementFreeVariables
                    , freeVariables rhsBody
                    , Set.singleton target
                    , Set.fromList (concatMap guardBindings laterGuards)
                    ]
            fresh = freshIdentifier name used
            GuardedRhs laterGuards' body' =
                substituteRhs name (Variable fresh) (GuardedRhs laterGuards rhsBody)
         in (renamePattern name fresh currentPat, laterGuards', body')
    guardBindings (PatGuard p _) = patternBindings p
    guardBindings _ = []

substituteStmt :: Identifier -> Expression -> Statement -> Statement
substituteStmt target replacement stmt = case stmt of
    TypeSignature name ty -> TypeSignature name (substitute target replacement ty)
    Definition partial name mType expr
        | name == target -> Definition partial name mType expr
        | name `Set.member` freeVariables replacement ->
            let fresh = freshIdentifier name (Set.unions [freeVariables replacement, freeVariables expr, Set.singleton target])
                expr' = substitute name (Variable fresh) expr
             in Definition partial fresh (fmap (substitute target replacement) mType) (substitute target replacement expr')
        | otherwise -> Definition partial name (fmap (substitute target replacement) mType) (substitute target replacement expr)
    FunctionDefinition partial name mType clauses
        | name == target -> FunctionDefinition partial name mType clauses
        | otherwise ->
            let (name', clauses') =
                    if name `Set.member` freeVariables replacement
                        then
                            let fresh = freshIdentifier name (Set.union (freeVariables replacement) (Set.singleton target))
                             in (fresh, map (renameClause name fresh) clauses)
                        else (name, clauses)
             in FunctionDefinition partial name' (fmap (substitute target replacement) mType)
                    (map (substituteClause target replacement) clauses')
    FunctionClause clause@(Clause name _ _ _)
        | name == target -> FunctionClause clause
        | otherwise -> FunctionClause (substituteClause target replacement clause)
    Evaluation expr -> Evaluation (substitute target replacement expr)
    other -> other
  where
    renameClause old new (Clause _ pats rhss wheres) =
        Clause new pats
            (map (substituteRhs old (Variable new)) rhss)
            (map (substituteStmt old (Variable new)) wheres)

substituteClause :: Identifier -> Expression -> Clause -> Clause
substituteClause target replacement (Clause name pats rhss wheres)
    | target `elem` concatMap patternBindings pats = Clause name pats rhss wheres
    | otherwise =
        let collisions = unique (filter (`Set.member` freeVariables replacement) (concatMap patternBindings pats))
            (pats', rhss', wheres') = foldl renameOne (pats, rhss, wheres) collisions
         in Clause name pats'
                (map (substituteRhs target replacement) rhss')
                (map (substituteStmt target replacement) wheres')
  where
    used = Set.unions [freeVariables replacement, Set.singleton target, Set.fromList (concatMap patternBindings pats)]
    renameOne (currentPats, currentRhss, currentWheres) old =
        let fresh = freshIdentifier old used
         in ( map (renamePattern old fresh) currentPats
            , map (substituteRhs old (Variable fresh)) currentRhss
            , map (substituteStmt old (Variable fresh)) currentWheres
            )

renamePattern :: Identifier -> Identifier -> Pattern -> Pattern
renamePattern old new pat = case pat of
    PatVar name | name == old -> PatVar new
    PatVar _ -> pat
    PatWild -> PatWild
    PatAs name inner -> PatAs (if name == old then new else name) (renamePattern old new inner)
    PatLit _ -> pat
    PatCon con ps -> PatCon con (map (renamePattern old new) ps)
    PatTuple ps -> PatTuple (map (renamePattern old new) ps)
    PatList ps -> PatList (map (renamePattern old new) ps)

unique :: Eq a => [a] -> [a]
unique [] = []
unique (x : xs) = x : unique (filter (/= x) xs)

alphaEquivalent :: Expression -> Expression -> Bool
alphaEquivalent leftExpression rightExpression =
    case (leftExpression, rightExpression) of
        (Variable id1, Variable id2) -> id1 == id2
        (Universe i, Universe j) -> i == j
        (Identity, Identity) -> True
        (Reflexivity, Reflexivity) -> True
        (J, J) -> True
        (VoidType, VoidType) -> True
        (Abort, Abort) -> True
        (Hole _, Hole _) -> True
        (MetaVar i, MetaVar j) -> i == j
        (Literal (LitFloat a), Literal (LitFloat b)) -> (isNaN a && isNaN b) || a == b
        (Literal l1, Literal l2) -> l1 == l2
        (PrimType pt1, PrimType pt2) -> pt1 == pt2
        (PrimOp op1, PrimOp op2) -> op1 == op2
        (Projection e1 f1, Projection e2 f2) -> f1 == f2 && alphaEquivalent e1 e2
        (RecordLiteral n1 fs1, RecordLiteral n2 fs2) ->
            n1 == n2
                && length fs1 == length fs2
                && and [f1 == f2 && alphaEquivalent e1 e2 | ((f1, e1), (f2, e2)) <- zip fs1 fs2]
        (Case t1 (Just (mv1, mtype1)) bs1, Case t2 (Just (mv2, mtype2)) bs2) ->
            let freshMotive = freshIdentifier mv1 (Set.unions [freeVariables mtype1, freeVariables mtype2])
                mtype1' = substitute mv1 (Variable freshMotive) mtype1
                mtype2' = substitute mv2 (Variable freshMotive) mtype2
             in alphaEquivalent t1 t2
                && alphaEquivalent mtype1' mtype2'
                && length bs1 == length bs2
                && and (zipWith branchEq bs1 bs2)
        (Case t1 Nothing bs1, Case t2 Nothing bs2) ->
            alphaEquivalent t1 t2 && length bs1 == length bs2 && and (zipWith branchEq bs1 bs2)
        (Case _ (Just _) _, Case _ Nothing _) -> False
        (Case _ Nothing _, Case _ (Just _) _) -> False
        (Let p1 ty1 d1 b1, Let p2 ty2 d2 b2) ->
            let typesMatch = case (ty1, ty2) of
                    (Nothing, Nothing) -> True
                    (Just t1, Just t2) -> alphaEquivalent t1 t2
                    _ -> False
             in typesMatch
                && alphaEquivalent d1 d2
                && if p1 == p2
                    then alphaEquivalent b1 b2
                    else
                        let fresh = freshIdentifier p1 (Set.union (freeVariables b1) (freeVariables b2))
                            renamed1 = substitute p1 (Variable fresh) b1
                            renamed2 = substitute p2 (Variable fresh) b2
                         in alphaEquivalent renamed1 renamed2
        (Application v1 f1 a1, Application v2 f2 a2) ->
            v1 == v2 && alphaEquivalent f1 f2 && alphaEquivalent a1 a2
        (Annotation t1 ty1, Annotation t2 ty2) ->
            alphaEquivalent t1 t2 && alphaEquivalent ty1 ty2
        (Tuple es1, Tuple es2) -> length es1 == length es2 && and (zipWith alphaEquivalent es1 es2)
        (Lambda v1 param1 type1 body1, Lambda v2 param2 type2 body2) ->
            let typesMatch = case (type1, type2) of
                    (Nothing, Nothing) -> True
                    (Just t1, Just t2) -> alphaEquivalent t1 t2
                    _ -> False
             in if v1 /= v2 || not typesMatch
                    then False
                    else
                        if param1 == param2
                            then alphaEquivalent body1 body2
                            else
                                let fresh = freshIdentifier param1 (Set.union (freeVariables body1) (freeVariables body2))
                                    renamedBody1 = substitute param1 (Variable fresh) body1
                                    renamedBody2 = substitute param2 (Variable fresh) body2
                                 in alphaEquivalent renamedBody1 renamedBody2
        (Pi v1 param1 dom1 codom1, Pi v2 param2 dom2 codom2)
            | v1 /= v2 || not (alphaEquivalent dom1 dom2) -> False
            | param1 == param2 -> alphaEquivalent codom1 codom2
            | otherwise ->
                let fresh = freshIdentifier param1 (Set.union (freeVariables codom1) (freeVariables codom2))
                    renamedCodom1 = substitute param1 (Variable fresh) codom1
                    renamedCodom2 = substitute param2 (Variable fresh) codom2
                 in alphaEquivalent renamedCodom1 renamedCodom2
        (Located _ e1, e2) -> alphaEquivalent e1 e2
        (e1, Located _ e2) -> alphaEquivalent e1 e2
        _ -> False
  where
    branchEq (CaseBranch p1 rhss1 wheres1) (CaseBranch p2 rhss2 wheres2) =
        alphaPattern p1 p2
            && length rhss1 == length rhss2
            && length wheres1 == length wheres2
            && let (rhss1', rhss2') = renameBinders (patternBindings p1) (patternBindings p2) rhss1 rhss2
                   (wheres1', wheres2') = renameStatementBinders (patternBindings p1) (patternBindings p2) wheres1 wheres2
                in and (zipWith rhsEq rhss1' rhss2') && and (zipWith statementEq wheres1' wheres2')

    renameBinders [] [] r1 r2 = (r1, r2)
    renameBinders (v1 : vs1) (v2 : vs2) r1 r2
        | v1 == v2 = renameBinders vs1 vs2 r1 r2
        | otherwise =
            let used = Set.unions (map freeVariablesRhs r1 ++ map freeVariablesRhs r2)
                fresh = freshIdentifier v1 used
                r1' = map (substRhsBinder v1 fresh) r1
                r2' = map (substRhsBinder v2 fresh) r2
             in renameBinders vs1 vs2 r1' r2'
    renameBinders _ _ r1 r2 = (r1, r2)

    renameStatementBinders [] [] s1 s2 = (s1, s2)
    renameStatementBinders (v1 : vs1) (v2 : vs2) s1 s2
        | v1 == v2 = renameStatementBinders vs1 vs2 s1 s2
        | otherwise =
            let used = Set.unions (map freeVariablesStmt (s1 ++ s2))
                fresh = freshIdentifier v1 used
             in renameStatementBinders vs1 vs2
                    (map (substituteStmt v1 (Variable fresh)) s1)
                    (map (substituteStmt v2 (Variable fresh)) s2)
    renameStatementBinders _ _ s1 s2 = (s1, s2)

    statementEq (TypeSignature n1 t1) (TypeSignature n2 t2) =
        n1 == n2 && alphaEquivalent t1 t2
    statementEq (Definition p1 n1 t1 e1) (Definition p2 n2 t2 e2) =
        p1 == p2 && n1 == n2 && maybeExprEq t1 t2 && alphaEquivalent e1 e2
    statementEq (FunctionDefinition p1 n1 t1 cs1) (FunctionDefinition p2 n2 t2 cs2) =
        p1 == p2 && n1 == n2 && maybeExprEq t1 t2 && length cs1 == length cs2 && and (zipWith clauseEq cs1 cs2)
    statementEq (FunctionClause c1) (FunctionClause c2) = clauseEq c1 c2
    statementEq (Evaluation e1) (Evaluation e2) = alphaEquivalent e1 e2
    statementEq s1 s2 = s1 == s2

    clauseEq (Clause n1 ps1 rs1 ws1) (Clause n2 ps2 rs2 ws2) =
        n1 == n2
            && length ps1 == length ps2
            && and (zipWith alphaPattern ps1 ps2)
            && length rs1 == length rs2
            && length ws1 == length ws2
            && let (rs1', rs2') = renameBinders (concatMap patternBindings ps1) (concatMap patternBindings ps2) rs1 rs2
                in and (zipWith rhsEq rs1' rs2') && and (zipWith statementEq ws1 ws2)

    maybeExprEq Nothing Nothing = True
    maybeExprEq (Just x) (Just y) = alphaEquivalent x y
    maybeExprEq _ _ = False

    substRhsBinder v fresh (GuardedRhs guards body) =
        let (guards', shadowed) = substGuardsBinder v fresh guards
            body' = if shadowed then body else substitute v (Variable fresh) body
         in GuardedRhs guards' body'

    substGuardsBinder _ _ [] = ([], False)
    substGuardsBinder v fresh (BoolGuard e : gs) =
        let (gs', shadowed) = substGuardsBinder v fresh gs
         in (BoolGuard (substitute v (Variable fresh) e) : gs', shadowed)
    substGuardsBinder v fresh (PatGuard pat e : gs) =
        let e' = substitute v (Variable fresh) e
         in if elem v (patternBindings pat)
                then (PatGuard pat e' : gs, True)
                else
                    let (gs', shadowed) = substGuardsBinder v fresh gs
                     in (PatGuard pat e' : gs', shadowed)

    rhsEq (GuardedRhs g1 b1) (GuardedRhs g2 b2) =
        goGuards g1 b1 g2 b2

    goGuards [] b1 [] b2 = alphaEquivalent b1 b2
    goGuards (BoolGuard e1 : gs1) b1 (BoolGuard e2 : gs2) b2 =
        alphaEquivalent e1 e2 && goGuards gs1 b1 gs2 b2
    goGuards (PatGuard p1 e1 : gs1) b1 (PatGuard p2 e2 : gs2) b2 =
        alphaPattern p1 p2
            && alphaEquivalent e1 e2
            && let (gs1', b1', gs2', b2') = renameGuardBinders (patternBindings p1) (patternBindings p2) gs1 b1 gs2 b2
                in goGuards gs1' b1' gs2' b2'
    goGuards _ _ _ _ = False

    renameGuardBinders [] [] gs1 b1 gs2 b2 = (gs1, b1, gs2, b2)
    renameGuardBinders (v1 : vs1) (v2 : vs2) gs1 b1 gs2 b2
        | v1 == v2 = renameGuardBinders vs1 vs2 gs1 b1 gs2 b2
        | otherwise =
            let used =
                    Set.unions
                        [ freeVariables b1
                        , freeVariables b2
                        , freeVariablesRhs (GuardedRhs gs1 b1)
                        , freeVariablesRhs (GuardedRhs gs2 b2)
                        ]
                fresh = freshIdentifier v1 used
                GuardedRhs gs1' b1' = substRhsBinder v1 fresh (GuardedRhs gs1 b1)
                GuardedRhs gs2' b2' = substRhsBinder v2 fresh (GuardedRhs gs2 b2)
             in renameGuardBinders vs1 vs2 gs1' b1' gs2' b2'
    renameGuardBinders _ _ gs1 b1 gs2 b2 = (gs1, b1, gs2, b2)
