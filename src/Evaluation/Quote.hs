{-# LANGUAGE OverloadedStrings #-}

{-
author: Walter Linhares
created: 2026-11-29
modified: 2026-12-26
-}

module Evaluation.Quote (
    quote,
    quoteNeutral,
    quoteNeutralPair,
    evaluateWeakHeadNormalForm,
    normalize,
) where

import AST (AccessConstant (..), CaseBranch (..), Clause (..), Expression (..), Guard (..), GuardedRhs (..), Identifier (..), Literal (..), Pattern (..), PrimOp, QuotientConstant (..), Statement (..), Visibility (..))
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Set (Set)
import qualified Data.Set as Set
import qualified Data.Text as Text
import Evaluation.Eval (evaluate, instantiateClosure)
import Evaluation.Primitive (primitiveArity, primitiveVisibilities)
import Evaluation.Value (Closure (..), Environment, Neutral (..), Value (..), castsAreErased, environmentEntries, environmentLookup, environmentNames, unwrapGlued)
import SourceResolution (resolveExpression)
import Substitution (freeVariables, freshIdentifier, patternBindings, statementBindings, substitute, substituteAll)

data QuoteResult = QuoteResult
    { qrFreeVars :: !(Set Identifier)
    , qrBlocked :: !(Map Int (Set Identifier))
    , qrBuild :: !(Map Int Identifier -> Expression)
    }

-- | creates a quote result with no free names or blocked levels.
pureQR :: Expression -> QuoteResult
pureQR expr = QuoteResult Set.empty Map.empty (const expr)

-- | applies an expression transformation after the quoted result is built.
mapQR :: (Expression -> Expression) -> QuoteResult -> QuoteResult
mapQR f res = res{qrBuild = f . qrBuild res}

-- | combines quote results while merging their free names and blocked levels.
combineQR :: (Expression -> Expression -> Expression) -> QuoteResult -> QuoteResult -> QuoteResult
combineQR f r1 r2 =
    QuoteResult
        (Set.union (qrFreeVars r1) (qrFreeVars r2))
        (Map.unionWith Set.union (qrBlocked r1) (qrBlocked r2))
        (\lvlMap -> f (qrBuild r1 lvlMap) (qrBuild r2 lvlMap))

-- | builds an explicit application spine from quoted arguments.
foldAppExplicit :: Expression -> [QuoteResult] -> QuoteResult
foldAppExplicit headExpr =
    foldl (combineQR (Application Explicit)) (pureQR headExpr)

-- | builds the application of a primitive operation, whose type arguments are hidden.
foldPrimitive :: PrimOp -> [QuoteResult] -> QuoteResult
foldPrimitive operation args =
    foldl (\function (visibility, argument) -> combineQR (Application visibility) function argument) (pureQR (PrimOp operation)) (zip (primitiveVisibilities operation) args)

-- | quotes a semantic value and resolves every binder in the output expression.
quote :: Set Identifier -> Value -> Expression
quote _ val = resolveExpression (qrBuild (quoteAt 0 val) Map.empty)

-- | quotes a value at a depth while retaining neutral level dependencies.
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
    VPrimQuotient constant args ->
        foldAppExplicit (Quotient constant) (map (quoteAt depth) args)
    VPrimAccess constant args ->
        foldAppExplicit (Access constant) (map (quoteAt depth) args)
    VPrimAccessRun args ->
        foldAppExplicit (Access AccessFix) (map (quoteAt depth) args)
    VPrimAccessRec carrier relation motive functional args ->
        foldAppExplicit (Access AccessFix) (map (quoteAt depth) ([carrier, relation, motive, functional] ++ args))
    VAxiom constant -> pureQR (Axiom constant)
    VPrimIdentity args ->
        foldAppExplicit Identity (map (quoteAt depth) args)
    VPrimReflexivity args ->
        foldAppExplicit Reflexivity (map (quoteAt depth) args)
    VPrimOp operation args ->
        foldPrimitive operation (map (quoteAt depth) args)
    VLit lit -> pureQR (Literal lit)
    VPrimType pt -> pureQR (PrimType pt)
    VVoidType -> pureQR VoidType
    VNeutral neu -> quoteNeutralRes depth neu
    VGlued neu unfolded ->
        if isLocalName neu || isBlockedOnEliminator unfolded
            then quoteNeutralRes depth neu
            else quoteAt depth unfolded
    VMetaVar _ -> pureQR (Hole Nothing)
    VHole _ -> pureQR (Hole Nothing)

-- | opens a closure at a fresh level and builds its corresponding binder.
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

-- | quotes a neutral term without introducing surrounding binders.
quoteNeutral :: Set Identifier -> Neutral -> Expression
quoteNeutral _ neutralTerm = qrBuild (quoteNeutralRes 0 neutralTerm) Map.empty

-- | quotes two neutrals with one shared level-name allocation.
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

-- | assigns fresh display names to levels while avoiding existing names.
pickLevelNames :: Int -> Set Identifier -> Map Int Identifier
pickLevelNames depth initialAvoid =
    snd (foldl step (initialAvoid, Map.empty) [0 .. depth - 1])
  where
    step (used, acc) lvl =
        let name = freshIdentifier (Identifier ("_l" <> Text.pack (show lvl))) used
         in (Set.insert name used, Map.insert lvl name acc)

-- | quotes neutral variables, applications, and eliminators at a given depth.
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
    NCase target _ branches env ->
        let printedTarget = case target of
                NStuck (VGlued neu _) -> neu
                _ -> target
         in quoteNeutralCase depth printedTarget branches env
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
    NQuotLift carrier relation target function respect quotient ->
        foldAppExplicit
            (Quotient QuotientLift)
            [ quoteAt depth carrier
            , quoteAt depth relation
            , quoteAt depth target
            , quoteAt depth function
            , quoteAt depth respect
            , quoteNeutralRes depth quotient
            ]
    NAccessFix a r c f x h ->
        foldAppExplicit (Access AccessFix) (map (quoteAt depth) [a, r, c, f, x, h])
    NAbort ty v ->
        combineQR
            (Application Explicit)
            (mapQR (Application Explicit Abort) (quoteAt depth ty))
            (quoteNeutralRes depth v)
    NStuck v -> quoteAt depth v
    NPrimOp operation args ->
        foldPrimitive operation (map (quoteAt depth) args)
    NByRun inner ->
        mapQR ByRun (quoteAt depth inner)
    NLocal name statements env ->
        quoteNeutralCase depth blockTarget (blockBranches name statements) env

{- | what a local definition is matched on when it is written out.
a block has no form of its own outside of a branch, so it is written as a match on a number whose one
branch fits always, holds the block and returns the name. that evaluates to the same definition again.
-}
blockTarget :: Neutral
blockTarget = NStuck (VLit (LitInt 0))

-- | the one branch of the match described above.
blockBranches :: Identifier -> [Statement] -> [CaseBranch]
blockBranches name statements = [CaseBranch PatWild [GuardedRhs [] (Variable name)] statements]

-- | tells whether a stuck term is a local definition itself, which must stay folded, since its body mentions it again.
isLocalName :: Neutral -> Bool
isLocalName neutral = case neutral of
    NLocal{} -> True
    _ -> False

-- | quotes case branches while closing over variables from the environment.
quoteNeutralCase :: Int -> Neutral -> [CaseBranch] -> Environment -> QuoteResult
quoteNeutralCase depth target branches env =
    let targetRes = quoteNeutralRes depth target
        shell = Case (Hole Nothing) Nothing branches
        branchVars = freeVariables shell
        binders = Set.fromList (concatMap branchBinders branches)
        needed =
            [ (name, quoteAt depth value)
            | (name, value) <- environmentEntries env
            , Set.member name branchVars
            , not (isSelfBinding name value)
            , not (isRecursiveDefinition name value)
            ]
        allNeededFree = Set.unions (map (qrFreeVars . snd) needed)
        allNeededLevelKeys = Map.keysSet (Map.unions (map (qrBlocked . snd) needed))
        baseAvoid = Set.unions [branchVars, binders, environmentNames env, allNeededFree]
        (_, lvlPhMap) =
            Set.foldl'
                ( \(used, acc) lvl ->
                    let ph = freshIdentifier (Identifier ("_lvl" <> Text.pack (show lvl))) used
                     in (Set.insert ph used, Map.insert lvl ph acc)
                )
                (baseAvoid, Map.empty)
                allNeededLevelKeys
        neededExprs = [(name, qrBuild valRes lvlPhMap) | (name, valRes) <- needed]
        closed = substituteAll (Map.fromList neededExprs) shell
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

-- | collects every binder spelling occurring in an expression.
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

-- | collects pattern, guard, and local binders from a branch.
allBindersBranch :: CaseBranch -> Set Identifier
allBindersBranch (CaseBranch pat rhss wheres) =
    Set.fromList (patternBindings pat)
        <> Set.unions (map allBindersRhs rhss)
        <> Set.fromList (concatMap statementBindings wheres)
        <> Set.unions (map allBindersStmt wheres)

-- | collects binders introduced by guards and the guarded body.
allBindersRhs :: GuardedRhs -> Set Identifier
allBindersRhs (GuardedRhs guards body) =
    Set.unions (map allBindersGuard guards) <> allBindersExpr body
  where
    allBindersGuard (BoolGuard cond) = allBindersExpr cond
    allBindersGuard (PatGuard pat gExpr) = Set.fromList (patternBindings pat) <> allBindersExpr gExpr

-- | collects names bound by a local statement.
allBindersStmt :: Statement -> Set Identifier
allBindersStmt stmt = case stmt of
    Definition _ name mType expr ->
        Set.insert name (maybe Set.empty allBindersExpr mType <> allBindersExpr expr)
    FunctionDefinition _ name mType clauses ->
        Set.insert name (maybe Set.empty allBindersExpr mType <> Set.unions (map allBindersClause clauses))
    FunctionClause clause -> allBindersClause clause
    _ -> Set.empty

-- | collects pattern and local binders from a clause.
allBindersClause :: Clause -> Set Identifier
allBindersClause (Clause _ pats rhss wheres) =
    Set.fromList (concatMap patternBindings pats)
        <> Set.unions (map allBindersRhs rhss)
        <> Set.fromList (concatMap statementBindings wheres)
        <> Set.unions (map allBindersStmt wheres)

-- | renames bound references in a branch without changing its patterns.
replaceBranchVars :: Map Identifier Identifier -> CaseBranch -> CaseBranch
replaceBranchVars renames (CaseBranch pat rhss wheres) =
    CaseBranch pat (map (replaceRhsVars renames) rhss) (map (replaceStmtVars renames) wheres)

-- | renames references in guarded expressions and their bodies.
replaceRhsVars :: Map Identifier Identifier -> GuardedRhs -> GuardedRhs
replaceRhsVars renames (GuardedRhs guards body) =
    GuardedRhs (map replaceGuardVars guards) (replaceExprVars renames body)
  where
    replaceGuardVars (BoolGuard cond) = BoolGuard (replaceExprVars renames cond)
    replaceGuardVars (PatGuard pat gExpr) = PatGuard pat (replaceExprVars renames gExpr)

-- | renames references in local statement expressions.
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

-- | renames variable references throughout an expression tree.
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

-- | detects values blocked on a neutral eliminator.
isBlockedOnEliminator :: Value -> Bool
isBlockedOnEliminator val = case unwrapGlued val of
    VNeutral neu -> isEliminatorNeutral neu
    VPrimOp operation args -> length args == primitiveArity operation
    _ -> False

-- | identifies neutral terms that represent eliminators.
isEliminatorNeutral :: Neutral -> Bool
isEliminatorNeutral neu = case neu of
    NCase{} -> True
    NJ{} -> True
    NQuotLift{} -> True
    NAccessFix{} -> True
    NAbort{} -> True
    NPrimOp{} -> True
    NApp fn _ _ -> isEliminatorNeutral fn
    NStuck inner -> isBlockedOnEliminator inner
    NLocal{} -> True
    _ -> False

-- | detects an environment binding that evaluates back to its own variable.
isSelfBinding :: Identifier -> Value -> Bool
isSelfBinding name value = case value of
    VNeutral (NVar other) -> other == name
    _ -> False

{- | detects a definition whose name stays when a term is written out, since its body mentions it again.
only a definition of the module may stay a name, because it captured nothing. a run has no folded
values, so there every definition that calls itself stays a name, and a run compares nothing.
-}
isRecursiveDefinition :: Identifier -> Value -> Bool
isRecursiveDefinition name value = case value of
    VGlued (NVar other) unfolded -> other == name && callsItself name unfolded
    VLambda _ _ _ closure -> castsAreErased (closureEnv closure) && callsItself name value
    _ -> False

-- | tells whether the environment of a function gives its name the same function.
callsItself :: Identifier -> Value -> Bool
callsItself name value = case unwrapGlued value of
    VLambda _ param _ (Closure closureParameter body closureEnvironment) ->
        case fmap unwrapGlued (environmentLookup name closureEnvironment) of
            Just (VLambda _ param' _ (Closure closureParameter' body' _)) ->
                param == param' && closureParameter == closureParameter' && body == body'
            _ -> False
    _ -> False

-- | lists names introduced by a branch pattern.
branchBinders :: CaseBranch -> [Identifier]
branchBinders (CaseBranch pat rhss wheres) =
    patternBindings pat
        ++ concat [patternBindings guardPattern | GuardedRhs guards _ <- rhss, PatGuard guardPattern _ <- guards]
        ++ concatMap statementBindings wheres

{- | evaluates an expression to weak head normal form without reducing under
binders or forcing nested glued thunks.
-}
evaluateWeakHeadNormalForm :: Environment -> Expression -> Expression
evaluateWeakHeadNormalForm env expr =
    resolveExpression (quoteWeakHeadTop env (evaluate env expr))

-- | quotes a top-level value while unfolding only when it is not stuck.
quoteWeakHeadTop :: Environment -> Value -> Expression
quoteWeakHeadTop outerEnv val = case val of
    VGlued neu unfolded ->
        if isBlockedOnEliminator unfolded
            then quoteWeakHeadNeutral outerEnv neu
            else quoteWeakHeadTop outerEnv unfolded
    _ -> quoteWeakHeadSub outerEnv val

-- | quotes a subvalue without reducing beneath its binders.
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
    VPrimQuotient constant args ->
        foldl (Application Explicit) (Quotient constant) (map (quoteWeakHeadSub outerEnv) args)
    VPrimAccess constant args ->
        foldl (Application Explicit) (Access constant) (map (quoteWeakHeadSub outerEnv) args)
    VPrimAccessRun args ->
        foldl (Application Explicit) (Access AccessFix) (map (quoteWeakHeadSub outerEnv) args)
    VPrimAccessRec carrier relation motive functional args ->
        foldl (Application Explicit) (Access AccessFix) (map (quoteWeakHeadSub outerEnv) ([carrier, relation, motive, functional] ++ args))
    VAxiom constant -> Axiom constant
    VPrimIdentity args ->
        foldl (Application Explicit) Identity (map (quoteWeakHeadSub outerEnv) args)
    VPrimReflexivity args ->
        foldl (Application Explicit) Reflexivity (map (quoteWeakHeadSub outerEnv) args)
    VPrimOp operation args ->
        foldl (\function (visibility, argument) -> Application visibility function (quoteWeakHeadSub outerEnv argument)) (PrimOp operation) (zip (primitiveVisibilities operation) args)
    VLit lit -> Literal lit
    VPrimType pt -> PrimType pt
    VVoidType -> VoidType
    VNeutral neu -> quoteWeakHeadNeutral outerEnv neu
    VGlued neu _ -> quoteWeakHeadNeutral outerEnv neu
    VMetaVar _ -> Hole Nothing
    VHole _ -> Hole Nothing

-- | quotes a closure while substituting only captured values used by its body.
quoteWeakHeadClosure :: Environment -> Identifier -> Closure -> (Identifier, Expression)
quoteWeakHeadClosure outerEnv _param (Closure cParam cBody cEnv) =
    let bodyFree = Set.delete cParam (freeVariables cBody)
        needed =
            [ (name, quoteWeakHeadSub outerEnv value)
            | (name, value) <- environmentEntries cEnv
            , Set.member name bodyFree
            , not (isSelfBinding name value)
            , not (isWeakHeadRecursive name value)
            ]
        replacementFree = Set.unions (map (freeVariables . snd) needed)
        avoid = Set.unions [replacementFree, freeVariables cBody, allBindersExpr cBody, environmentNames cEnv]
        cParam' = if Set.member cParam replacementFree then freshIdentifier cParam avoid else cParam
        renamedBody =
            if cParam' /= cParam
                then substitute cParam (Variable cParam') cBody
                else cBody
     in (cParam', substituteAll (Map.fromList needed) renamedBody)

-- | detects a recursive closure that must remain an external reference.
isWeakHeadRecursive :: Identifier -> Value -> Bool
isWeakHeadRecursive name value = case value of
    VGlued (NVar other) _ -> other == name
    VLambda _ _ _ closure -> castsAreErased (closureEnv closure) && callsItself name value
    _ -> False

-- | quotes a neutral value and closes over required case-branch variables.
quoteWeakHeadNeutral :: Environment -> Neutral -> Expression
quoteWeakHeadNeutral outerEnv neutralTerm = case neutralTerm of
    NVar x -> Variable x
    NLevel lvl -> Variable (Identifier ("_l" <> Text.pack (show lvl)))
    NMetaVar i -> MetaVar i
    NHole _ -> Hole Nothing
    NApp neu vis arg ->
        Application vis (quoteWeakHeadNeutral outerEnv neu) (quoteWeakHeadSub outerEnv arg)
    NCase target _ branches env ->
        let shell = Case (Hole Nothing) Nothing branches
            branchVars = freeVariables shell
            needed =
                [ (name, quoteWeakHeadSub outerEnv value)
                | (name, value) <- environmentEntries env
                , Set.member name branchVars
                , not (isSelfBinding name value)
                , not (isWeakHeadRecursive name value)
                ]
         in case substituteAll (Map.fromList needed) shell of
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
    NQuotLift carrier relation target function respect quotient ->
        foldl
            (Application Explicit)
            (Quotient QuotientLift)
            [ quoteWeakHeadSub outerEnv carrier
            , quoteWeakHeadSub outerEnv relation
            , quoteWeakHeadSub outerEnv target
            , quoteWeakHeadSub outerEnv function
            , quoteWeakHeadSub outerEnv respect
            , quoteWeakHeadNeutral outerEnv quotient
            ]
    NAccessFix a r c f x h ->
        foldl (Application Explicit) (Access AccessFix) (map (quoteWeakHeadSub outerEnv) [a, r, c, f, x, h])
    NAbort ty v ->
        Application Explicit (Application Explicit Abort (quoteWeakHeadSub outerEnv ty)) (quoteWeakHeadNeutral outerEnv v)
    NStuck v -> quoteWeakHeadSub outerEnv v
    NPrimOp operation args ->
        foldl (\function (visibility, argument) -> Application visibility function (quoteWeakHeadSub outerEnv argument)) (PrimOp operation) (zip (primitiveVisibilities operation) args)
    NByRun inner ->
        ByRun (quoteWeakHeadSub outerEnv inner)
    NLocal name statements env ->
        quoteWeakHeadNeutral outerEnv (NCase blockTarget Nothing (blockBranches name statements) env)

-- | fully normalizes an expression by evaluating under binders.
normalize :: Environment -> Expression -> Expression
normalize env expr =
    quote (environmentNames env `Set.union` freeVariables expr) (evaluate env expr)
