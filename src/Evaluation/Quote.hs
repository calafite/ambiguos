{-# LANGUAGE OverloadedStrings #-}

module Evaluation.Quote
    ( quote
    , quoteNeutral
    , quoteNeutralPair
    , evaluateWeakHeadNormalForm
    , normalize
    ) where

import AST (CaseBranch (..), Clause (..), Expression (..), Guard (..), GuardedRhs (..), Identifier (..), Statement (..), Visibility (..))
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Set (Set)
import qualified Data.Set as Set
import qualified Data.Text as Text
import Evaluation.Eval (evaluate, instantiateClosure)
import Evaluation.Primitive (primitiveArity)
import Evaluation.Value (Closure (..), Environment, Neutral (..), Value (..), unwrapGlued)
import Substitution (freeVariables, freshIdentifier, patternBindings, statementBindings, substitute)

data QuoteResult = QuoteResult
    { qrFreeVars :: !(Set Identifier)
    , qrBlocked :: !(Map Int (Set Identifier))
    , qrBuild :: !(Map Int Identifier -> Expression)
    }

pureQR :: Expression -> QuoteResult
pureQR expr = QuoteResult Set.empty Map.empty (const expr)

mapQR :: (Expression -> Expression) -> QuoteResult -> QuoteResult
mapQR f res = res{qrBuild = f . qrBuild res}

combineQR :: (Expression -> Expression -> Expression) -> QuoteResult -> QuoteResult -> QuoteResult
combineQR f r1 r2 =
    QuoteResult
        (Set.union (qrFreeVars r1) (qrFreeVars r2))
        (Map.unionWith Set.union (qrBlocked r1) (qrBlocked r2))
        (\lvlMap -> f (qrBuild r1 lvlMap) (qrBuild r2 lvlMap))

foldAppExplicit :: Expression -> [QuoteResult] -> QuoteResult
foldAppExplicit headExpr =
    foldl (combineQR (Application Explicit)) (pureQR headExpr)

-- | Quotation: convert a semantic value back to an expression.
quote :: Set Identifier -> Value -> Expression
quote _ val = qrBuild (quoteAt 0 val) Map.empty

quoteAt :: Int -> Value -> QuoteResult
quoteAt depth val = case val of
    VUniverse lvl -> pureQR (Universe lvl)
    VPi vis param dom clos ->
        let domRes = quoteAt depth dom
            (param', bodyFree, bodyBlocked, buildBody) = quoteBinder depth param clos
         in QuoteResult
                (Set.union (qrFreeVars domRes) bodyFree)
                (Map.unionWith Set.union (qrBlocked domRes) bodyBlocked)
                (\lvlMap -> Pi vis param' (qrBuild domRes lvlMap) (buildBody lvlMap))
    VLambda vis param mType clos ->
        let mTypeRes = fmap (quoteAt depth) mType
            (param', bodyFree, bodyBlocked, buildBody) = quoteBinder depth param clos
            typeFree = maybe Set.empty qrFreeVars mTypeRes
            typeBlocked = maybe Map.empty qrBlocked mTypeRes
         in QuoteResult
                (Set.union typeFree bodyFree)
                (Map.unionWith Set.union typeBlocked bodyBlocked)
                (\lvlMap -> Lambda vis param' (fmap (\r -> qrBuild r lvlMap) mTypeRes) (buildBody lvlMap))
    VCon con args ->
        foldl
            (\acc (vis, a) -> combineQR (Application vis) acc (quoteAt depth a))
            (pureQR (Variable con))
            args
    VId a x y ->
        foldAppExplicit Identity [quoteAt depth a, quoteAt depth x, quoteAt depth y]
    VRefl a x ->
        foldAppExplicit Reflexivity [quoteAt depth a, quoteAt depth x]
    VPrimJ args ->
        foldAppExplicit J (map (quoteAt depth) args)
    VPrimAbort args ->
        foldAppExplicit Abort (map (quoteAt depth) args)
    VPrimIdentity args ->
        foldAppExplicit Identity (map (quoteAt depth) args)
    VPrimReflexivity args ->
        foldAppExplicit Reflexivity (map (quoteAt depth) args)
    VPrimOp operation args ->
        foldAppExplicit (PrimOp operation) (map (quoteAt depth) args)
    VLit lit -> pureQR (Literal lit)
    VPrimType pt -> pureQR (PrimType pt)
    VVoidType -> pureQR VoidType
    VNeutral neu -> quoteNeutralRes depth neu
    VGlued neu unfolded ->
        if isBlockedOnEliminator unfolded
            then quoteNeutralRes depth neu
            else quoteAt depth unfolded
    VMetaVar _ -> pureQR (Hole Nothing)
    VHole _ -> pureQR (Hole Nothing)

quoteBinder ::
    Int ->
    Identifier ->
    Closure ->
    (Identifier, Set Identifier, Map Int (Set Identifier), Map Int Identifier -> Expression)
quoteBinder depth param clos =
    let bodyRes = quoteAt (depth + 1) (instantiateClosure clos (VNeutral (NLevel depth)))
        bodyFree = qrFreeVars bodyRes
        blockedForDepth = Map.findWithDefault Set.empty depth (qrBlocked bodyRes)
        avoid = Set.union bodyFree blockedForDepth
        param' = if Set.member param avoid then freshIdentifier param avoid else param
        remainingBlocked = Map.map (Set.insert param') (Map.delete depth (qrBlocked bodyRes))
     in (param', bodyFree, remainingBlocked, \lvlMap -> qrBuild bodyRes (Map.insert depth param' lvlMap))

quoteNeutral :: Set Identifier -> Neutral -> Expression
quoteNeutral _ neutralTerm = qrBuild (quoteNeutralRes 0 neutralTerm) Map.empty

quoteNeutralPair :: Int -> Neutral -> Neutral -> (Expression, Expression)
quoteNeutralPair depth n1 n2 =
    let r1 = quoteNeutralRes depth n1
        r2 = quoteNeutralRes depth n2
        avoid =
            Set.unions
                [ qrFreeVars r1
                , qrFreeVars r2
                , Map.foldr Set.union Set.empty (qrBlocked r1)
                , Map.foldr Set.union Set.empty (qrBlocked r2)
                ]
        lvlMap = pickLevelNames depth avoid
     in (qrBuild r1 lvlMap, qrBuild r2 lvlMap)

pickLevelNames :: Int -> Set Identifier -> Map Int Identifier
pickLevelNames depth initialAvoid =
    snd (foldl step (initialAvoid, Map.empty) [0 .. depth - 1])
  where
    step (used, acc) lvl =
        let name = freshIdentifier (Identifier ("_l" <> Text.pack (show lvl))) used
         in (Set.insert name used, Map.insert lvl name acc)

quoteNeutralRes :: Int -> Neutral -> QuoteResult
quoteNeutralRes depth neutralTerm = case neutralTerm of
    NVar x -> QuoteResult (Set.singleton x) Map.empty (const (Variable x))
    NLevel lvl ->
        QuoteResult
            Set.empty
            (Map.singleton lvl Set.empty)
            (\lvlMap -> Variable (Map.findWithDefault (Identifier ("_l" <> Text.pack (show lvl))) lvl lvlMap))
    NMetaVar i -> pureQR (MetaVar i)
    NHole _ -> pureQR (Hole Nothing)
    NApp neu vis arg ->
        combineQR (Application vis) (quoteNeutralRes depth neu) (quoteAt depth arg)
    NCase target branches env ->
        quoteNeutralCase depth target branches env
    NJ a x p d y prf ->
        foldAppExplicit
            J
            [ quoteAt depth a
            , quoteAt depth x
            , quoteAt depth p
            , quoteAt depth d
            , quoteAt depth y
            , quoteNeutralRes depth prf
            ]
    NAbort ty v ->
        combineQR
            (Application Explicit)
            (mapQR (Application Explicit Abort) (quoteAt depth ty))
            (quoteNeutralRes depth v)
    NStuck v -> quoteAt depth v
    NPrimOp operation args ->
        foldAppExplicit (PrimOp operation) (map (quoteAt depth) args)
    NByRun inner ->
        mapQR ByRun (quoteAt depth inner)

quoteNeutralCase :: Int -> Neutral -> [CaseBranch] -> Environment -> QuoteResult
quoteNeutralCase depth target branches env =
    let targetRes = quoteNeutralRes depth target
        shell = Case (Hole Nothing) Nothing branches
        branchVars = freeVariables shell
        binders = Set.fromList (concatMap branchBinders branches)
        needed =
            [ (name, quoteAt depth value)
            | (name, value) <- Map.toList env
            , Set.member name branchVars
            , not (isSelfBinding name value)
            , not (isRecursiveDefinition name value)
            ]
        allNeededFree = Set.unions (map (qrFreeVars . snd) needed)
        allNeededLevelKeys = Map.keysSet (Map.unions (map (qrBlocked . snd) needed))
        baseAvoid = Set.unions [branchVars, binders, Map.keysSet env, allNeededFree]
        (avoidWithLvlPh, lvlPhMap) =
            Set.foldl'
                (\(used, acc) lvl ->
                    let ph = freshIdentifier (Identifier ("_lvl" <> Text.pack (show lvl))) used
                     in (Set.insert ph used, Map.insert lvl ph acc)
                )
                (baseAvoid, Map.empty)
                allNeededLevelKeys
        neededExprs = [(name, qrBuild valRes lvlPhMap) | (name, valRes) <- needed]
        closed = substituteSimultaneous avoidWithLvlPh neededExprs shell
        closedBranches = case closed of
            Case _ _ bs -> bs
            _ -> branches
        closedFree = freeVariables (Case (Hole Nothing) Nothing closedBranches)
        lvlPhSet = Set.fromList (Map.elems lvlPhMap)
        actualFree = Set.difference closedFree lvlPhSet
        activeLevels = Set.fromList [lvl | (lvl, ph) <- Map.toList lvlPhMap, Set.member ph closedFree]
        closedBinders = allBindersExpr closed
        neededBlocked = Map.fromSet (const closedBinders) activeLevels
        buildCase lvlMap =
            let phToFinal = Map.fromList [(ph, Map.findWithDefault ph lvl lvlMap) | (lvl, ph) <- Map.toList lvlPhMap]
                branchesFinal =
                    if Map.null phToFinal
                        then closedBranches
                        else map (replaceBranchVars phToFinal) closedBranches
             in Case (qrBuild targetRes lvlMap) Nothing branchesFinal
     in QuoteResult
            (Set.union (qrFreeVars targetRes) actualFree)
            (Map.unionWith Set.union (qrBlocked targetRes) neededBlocked)
            buildCase

allBindersExpr :: Expression -> Set Identifier
allBindersExpr expr = case expr of
    Lambda _ param mType body ->
        Set.insert param (maybe Set.empty allBindersExpr mType <> allBindersExpr body)
    Pi _ param dom codom ->
        Set.insert param (allBindersExpr dom <> allBindersExpr codom)
    Let param mType defExpr body ->
        Set.insert param (maybe Set.empty allBindersExpr mType <> allBindersExpr defExpr <> allBindersExpr body)
    Application _ fn arg ->
        allBindersExpr fn <> allBindersExpr arg
    Annotation term ty ->
        allBindersExpr term <> allBindersExpr ty
    Case target mMotive branches ->
        allBindersExpr target
            <> maybe Set.empty (\(mv, mt) -> Set.insert mv (allBindersExpr mt)) mMotive
            <> Set.unions (map allBindersBranch branches)
    Located _ inner -> allBindersExpr inner
    ByRun inner -> allBindersExpr inner
    Projection term _ -> allBindersExpr term
    RecordLiteral _ fields -> Set.unions (map (allBindersExpr . snd) fields)
    Tuple elems -> Set.unions (map allBindersExpr elems)
    _ -> Set.empty

allBindersBranch :: CaseBranch -> Set Identifier
allBindersBranch (CaseBranch pat rhss wheres) =
    Set.fromList (patternBindings pat)
        <> Set.unions (map allBindersRhs rhss)
        <> Set.fromList (concatMap statementBindings wheres)
        <> Set.unions (map allBindersStmt wheres)

allBindersRhs :: GuardedRhs -> Set Identifier
allBindersRhs (GuardedRhs guards body) =
    Set.unions (map allBindersGuard guards) <> allBindersExpr body
  where
    allBindersGuard (BoolGuard cond) = allBindersExpr cond
    allBindersGuard (PatGuard pat gExpr) = Set.fromList (patternBindings pat) <> allBindersExpr gExpr

allBindersStmt :: Statement -> Set Identifier
allBindersStmt stmt = case stmt of
    Definition _ name mType expr ->
        Set.insert name (maybe Set.empty allBindersExpr mType <> allBindersExpr expr)
    FunctionDefinition _ name mType clauses ->
        Set.insert name (maybe Set.empty allBindersExpr mType <> Set.unions (map allBindersClause clauses))
    FunctionClause clause -> allBindersClause clause
    _ -> Set.empty

allBindersClause :: Clause -> Set Identifier
allBindersClause (Clause _ pats rhss wheres) =
    Set.fromList (concatMap patternBindings pats)
        <> Set.unions (map allBindersRhs rhss)
        <> Set.fromList (concatMap statementBindings wheres)
        <> Set.unions (map allBindersStmt wheres)

replaceBranchVars :: Map Identifier Identifier -> CaseBranch -> CaseBranch
replaceBranchVars renames (CaseBranch pat rhss wheres) =
    CaseBranch pat (map (replaceRhsVars renames) rhss) (map (replaceStmtVars renames) wheres)

replaceRhsVars :: Map Identifier Identifier -> GuardedRhs -> GuardedRhs
replaceRhsVars renames (GuardedRhs guards body) =
    GuardedRhs (map replaceGuardVars guards) (replaceExprVars renames body)
  where
    replaceGuardVars (BoolGuard cond) = BoolGuard (replaceExprVars renames cond)
    replaceGuardVars (PatGuard pat gExpr) = PatGuard pat (replaceExprVars renames gExpr)

replaceStmtVars :: Map Identifier Identifier -> Statement -> Statement
replaceStmtVars renames stmt = case stmt of
    TypeSignature name ty -> TypeSignature name (replaceExprVars renames ty)
    Definition partial name mType expr ->
        Definition partial name (fmap (replaceExprVars renames) mType) (replaceExprVars renames expr)
    FunctionDefinition partial name mType clauses ->
        FunctionDefinition partial name (fmap (replaceExprVars renames) mType) (map replaceClauseVars clauses)
    FunctionClause clause -> FunctionClause (replaceClauseVars clause)
    Evaluation expr -> Evaluation (replaceExprVars renames expr)
    other -> other
  where
    replaceClauseVars (Clause name pats rhss wheres) =
        Clause name pats (map (replaceRhsVars renames) rhss) (map (replaceStmtVars renames) wheres)

replaceExprVars :: Map Identifier Identifier -> Expression -> Expression
replaceExprVars renames expr = case expr of
    Variable name -> Variable (Map.findWithDefault name name renames)
    Lambda vis param mType body ->
        Lambda vis param (fmap (replaceExprVars renames) mType) (replaceExprVars renames body)
    Pi vis param dom codom ->
        Pi vis param (replaceExprVars renames dom) (replaceExprVars renames codom)
    Let param mType defExpr body ->
        Let param (fmap (replaceExprVars renames) mType) (replaceExprVars renames defExpr) (replaceExprVars renames body)
    Application vis fn arg ->
        Application vis (replaceExprVars renames fn) (replaceExprVars renames arg)
    Annotation term ty ->
        Annotation (replaceExprVars renames term) (replaceExprVars renames ty)
    Case target mMotive branches ->
        Case
            (replaceExprVars renames target)
            (fmap (\(mv, mt) -> (mv, replaceExprVars renames mt)) mMotive)
            (map (replaceBranchVars renames) branches)
    Located sp inner -> Located sp (replaceExprVars renames inner)
    ByRun inner -> ByRun (replaceExprVars renames inner)
    Projection term field -> Projection (replaceExprVars renames term) field
    RecordLiteral name fields -> RecordLiteral name [(f, replaceExprVars renames e) | (f, e) <- fields]
    Tuple elems -> Tuple (map (replaceExprVars renames) elems)
    other -> other

isBlockedOnEliminator :: Value -> Bool
isBlockedOnEliminator val = case unwrapGlued val of
    VNeutral neu -> isEliminatorNeutral neu
    VPrimOp operation args -> length args == primitiveArity operation
    _ -> False

isEliminatorNeutral :: Neutral -> Bool
isEliminatorNeutral neu = case neu of
    NCase {} -> True
    NJ {} -> True
    NAbort {} -> True
    NPrimOp {} -> True
    NApp fn _ _ -> isEliminatorNeutral fn
    NStuck inner -> isBlockedOnEliminator inner
    _ -> False

isSelfBinding :: Identifier -> Value -> Bool
isSelfBinding name value = case value of
    VNeutral (NVar other) -> other == name
    _ -> False

isRecursiveDefinition :: Identifier -> Value -> Bool
isRecursiveDefinition name value = case unwrapGlued value of
    VLambda _ param _ (Closure closureParameter body closureEnvironment) ->
        case fmap unwrapGlued (Map.lookup name closureEnvironment) of
            Just (VLambda _ param' _ (Closure closureParameter' body' _)) ->
                param == param' && closureParameter == closureParameter' && body == body'
            _ -> False
    _ -> False

branchBinders :: CaseBranch -> [Identifier]
branchBinders (CaseBranch pat rhss wheres) =
    patternBindings pat
        ++ concat [patternBindings guardPattern | GuardedRhs guards _ <- rhss, PatGuard guardPattern _ <- guards]
        ++ concatMap statementBindings wheres

substituteSimultaneous :: Set Identifier -> [(Identifier, Expression)] -> Expression -> Expression
substituteSimultaneous extraAvoid bindings targetExpr
    | null bindings = targetExpr
    | otherwise =
        let avoid =
                Set.unions
                    ( extraAvoid
                        : freeVariables targetExpr
                        : allBindersExpr targetExpr
                        : map (freeVariables . snd) bindings
                    )
            (_, placeholders) = foldl pickPlaceholder (avoid, []) bindings
            pickPlaceholder (used, acc) (name, replacement) =
                let placeholder = freshIdentifier (Identifier "_env") used
                 in (Set.insert placeholder used, (name, placeholder, replacement) : acc)
            renamed = foldl (\acc (name, placeholder, _) -> substitute name (Variable placeholder) acc) targetExpr placeholders
         in foldl (\acc (_, placeholder, replacement) -> substitute placeholder replacement acc) renamed placeholders

-- | Evaluates an expression to weak head normal form without reducing under
-- binders or forcing nested glued thunks.
evaluateWeakHeadNormalForm :: Environment -> Expression -> Expression
evaluateWeakHeadNormalForm env expr =
    quoteWeakHeadTop env (evaluate env expr)

quoteWeakHeadTop :: Environment -> Value -> Expression
quoteWeakHeadTop outerEnv val = case val of
    VGlued neu unfolded ->
        if isBlockedOnEliminator unfolded
            then quoteWeakHeadNeutral outerEnv neu
            else quoteWeakHeadTop outerEnv unfolded
    _ -> quoteWeakHeadSub outerEnv val

quoteWeakHeadSub :: Environment -> Value -> Expression
quoteWeakHeadSub outerEnv val = case val of
    VUniverse lvl -> Universe lvl
    VPi vis param dom clos ->
        let (param', body) = quoteWeakHeadClosure outerEnv param clos
         in Pi vis param' (quoteWeakHeadSub outerEnv dom) body
    VLambda vis param mType clos ->
        let (param', body) = quoteWeakHeadClosure outerEnv param clos
         in Lambda vis param' (fmap (quoteWeakHeadSub outerEnv) mType) body
    VCon con args ->
        foldl (\acc (vis, a) -> Application vis acc (quoteWeakHeadSub outerEnv a)) (Variable con) args
    VId a x y ->
        foldl (Application Explicit) Identity (map (quoteWeakHeadSub outerEnv) [a, x, y])
    VRefl a x ->
        foldl (Application Explicit) Reflexivity (map (quoteWeakHeadSub outerEnv) [a, x])
    VPrimJ args ->
        foldl (Application Explicit) J (map (quoteWeakHeadSub outerEnv) args)
    VPrimAbort args ->
        foldl (Application Explicit) Abort (map (quoteWeakHeadSub outerEnv) args)
    VPrimIdentity args ->
        foldl (Application Explicit) Identity (map (quoteWeakHeadSub outerEnv) args)
    VPrimReflexivity args ->
        foldl (Application Explicit) Reflexivity (map (quoteWeakHeadSub outerEnv) args)
    VPrimOp operation args ->
        foldl (Application Explicit) (PrimOp operation) (map (quoteWeakHeadSub outerEnv) args)
    VLit lit -> Literal lit
    VPrimType pt -> PrimType pt
    VVoidType -> VoidType
    VNeutral neu -> quoteWeakHeadNeutral outerEnv neu
    VGlued neu _ -> quoteWeakHeadNeutral outerEnv neu
    VMetaVar _ -> Hole Nothing
    VHole _ -> Hole Nothing

quoteWeakHeadClosure :: Environment -> Identifier -> Closure -> (Identifier, Expression)
quoteWeakHeadClosure outerEnv _param (Closure cParam cBody cEnv) =
    let bodyFree = Set.delete cParam (freeVariables cBody)
        needed =
            [ (name, quoteWeakHeadSub outerEnv value)
            | (name, value) <- Map.toList cEnv
            , Set.member name bodyFree
            , not (isSelfBinding name value)
            , not (isSameOuterEntry outerEnv name value)
            , not (isWeakHeadRecursive name value)
            ]
        replacementFree = Set.unions (map (freeVariables . snd) needed)
        avoid = Set.unions [replacementFree, freeVariables cBody, allBindersExpr cBody, Map.keysSet cEnv]
        cParam' = if Set.member cParam replacementFree then freshIdentifier cParam avoid else cParam
        renamedBody =
            if cParam' /= cParam
                then substitute cParam (Variable cParam') cBody
                else cBody
     in (cParam', substituteSimultaneous avoid needed renamedBody)

isWeakHeadRecursive :: Identifier -> Value -> Bool
isWeakHeadRecursive name value = case value of
    VGlued (NVar other) _ -> other == name
    VLambda _ param _ (Closure closureParameter body closureEnvironment) ->
        case Map.lookup name closureEnvironment of
            Just (VLambda _ param' _ (Closure closureParameter' body' _)) ->
                param == param' && closureParameter == closureParameter' && body == body'
            Just (VGlued (NVar other) _) -> other == name
            _ -> False
    _ -> False

isSameOuterEntry :: Environment -> Identifier -> Value -> Bool
isSameOuterEntry outerEnv name value = case Map.lookup name outerEnv of
    Nothing -> False
    Just outerValue -> sameOuterHead outerValue value
  where
    sameOuterHead (VGlued (NVar n1) _) (VGlued (NVar n2) _) = n1 == name && n2 == name
    sameOuterHead (VNeutral (NVar n1)) (VNeutral (NVar n2)) = n1 == name && n2 == name
    sameOuterHead (VCon c1 []) (VCon c2 []) = c1 == name && c2 == name
    sameOuterHead _ _ = False

quoteWeakHeadNeutral :: Environment -> Neutral -> Expression
quoteWeakHeadNeutral outerEnv neutralTerm = case neutralTerm of
    NVar x -> Variable x
    NLevel lvl -> Variable (Identifier ("_l" <> Text.pack (show lvl)))
    NMetaVar i -> MetaVar i
    NHole _ -> Hole Nothing
    NApp neu vis arg ->
        Application vis (quoteWeakHeadNeutral outerEnv neu) (quoteWeakHeadSub outerEnv arg)
    NCase target branches env ->
        let shell = Case (Hole Nothing) Nothing branches
            branchVars = freeVariables shell
            needed =
                [ (name, quoteWeakHeadSub outerEnv value)
                | (name, value) <- Map.toList env
                , Set.member name branchVars
                , not (isSelfBinding name value)
                , not (isSameOuterEntry outerEnv name value)
                , not (isWeakHeadRecursive name value)
                ]
            extraAvoid = Set.unions [Set.fromList (concatMap branchBinders branches), Map.keysSet env]
         in case substituteSimultaneous extraAvoid needed shell of
                Case _ ann branches' -> Case (quoteWeakHeadNeutral outerEnv target) ann branches'
                other -> other
    NJ a x p d y prf ->
        foldl
            (Application Explicit)
            J
            [ quoteWeakHeadSub outerEnv a
            , quoteWeakHeadSub outerEnv x
            , quoteWeakHeadSub outerEnv p
            , quoteWeakHeadSub outerEnv d
            , quoteWeakHeadSub outerEnv y
            , quoteWeakHeadNeutral outerEnv prf
            ]
    NAbort ty v ->
        Application Explicit (Application Explicit Abort (quoteWeakHeadSub outerEnv ty)) (quoteWeakHeadNeutral outerEnv v)
    NStuck v -> quoteWeakHeadSub outerEnv v
    NPrimOp operation args ->
        foldl (Application Explicit) (PrimOp operation) (map (quoteWeakHeadSub outerEnv) args)
    NByRun inner ->
        ByRun (quoteWeakHeadSub outerEnv inner)

-- | Fully normalizes an expression (evaluates under binders).
normalize :: Environment -> Expression -> Expression
normalize env expr =
    quote (Map.keysSet env `Set.union` freeVariables expr) (evaluate env expr)
