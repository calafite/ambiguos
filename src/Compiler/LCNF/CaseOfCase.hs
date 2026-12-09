-- | Bounded case-of-case. A join whose body is a linear run of bindings ending
-- in a case on one of the join's parameters (or on a value computed from it)
-- is the continuation of a producer that jumps to it. Every parameter is bound
-- to its own fresh variable at each jump, so the arguments keep their parallel
-- meaning. When the
-- continuation is small and the producer jumps to it only a few times, every
-- jump is replaced by a fresh copy of the continuation, so the producer's
-- result meets the case directly (and the simplifier can then pick a branch
-- when the result is a known constructor). The join disappears. A copy runs at
-- exactly the old jump point, so effect order is unchanged.
module Compiler.LCNF.CaseOfCase
    ( CaseOfCaseError (..)
    , CaseOfCaseStats (..)
    , caseOfCaseLCNF
    ) where

import Compiler.LCNF
import Compiler.LCNF.Inline (codeSize)
import Compiler.LCNF.Lint (LCNFLintError, lintClosedLCNF)
import Control.Monad.State.Strict (State, get, modify', put, runState)
import qualified Data.Map.Strict as Map
import Data.Map.Strict (Map)

data CaseOfCaseError
    = CaseOfCaseInvalid ![LCNFLintError]
    | CaseOfCaseInvalidOutput ![LCNFLintError]
    deriving (Eq, Show)

data CaseOfCaseStats = CaseOfCaseStats
    { removedCaseJoins :: !Int
    , rewrittenCaseJumps :: !Int
    , insertedCaseNodes :: !Int
    , skippedCaseCandidates :: !Int
    }
    deriving (Eq, Show)

instance Semigroup CaseOfCaseStats where
    CaseOfCaseStats a b c d <> CaseOfCaseStats a' b' c' d' = CaseOfCaseStats (a + a') (b + b') (c + c') (d + d')

instance Monoid CaseOfCaseStats where
    mempty = CaseOfCaseStats 0 0 0 0

maxSites, maxContinuationSize, maxInsertedNodes :: Int
maxSites = 8
maxContinuationSize = 40
maxInsertedNodes = 256

caseOfCaseLCNF :: CModule -> Either CaseOfCaseError (CModule, CaseOfCaseStats)
caseOfCaseLCNF cmodule = do
    either (Left . CaseOfCaseInvalid) Right (lintClosedLCNF cmodule)
    let results = Map.map rewriteDeclaration (cmoduleDeclarations cmodule)
        result = cmodule{cmoduleDeclarations = Map.map fst results}
    either (Left . CaseOfCaseInvalidOutput) Right (lintClosedLCNF result)
    pure (result, mconcat (map snd (Map.elems results)))

data Gen = Gen
    { genVar :: !Int
    , genJoin :: !Int
    , genStats :: !CaseOfCaseStats
    }

type Rewrite = State Gen

freshVar :: Rewrite VarId
freshVar = do
    state <- get
    put state{genVar = genVar state + 1}
    pure (VarId (genVar state))

freshJoin :: Rewrite JoinId
freshJoin = do
    state <- get
    put state{genJoin = genJoin state + 1}
    pure (JoinId (genJoin state))

record :: CaseOfCaseStats -> Rewrite ()
record stats = modify' (\state -> state{genStats = genStats state <> stats})

rewriteDeclaration :: FunDecl -> (FunDecl, CaseOfCaseStats)
rewriteDeclaration declaration =
    let body = funBody declaration
        start = Gen (1 + maximum (0 : map unVarId (map paramId (funParams declaration) ++ codeVars body))) (1 + maximum (-1 : map unJoinId (codeJoins body))) mempty
        (body', final) = runState (rewrite body) start
     in (declaration{funBody = body'}, genStats final)

altBody :: Alt -> Code
altBody alternative = case alternative of
    AltCtor _ _ body -> body
    AltLit _ body -> body
    AltDefault body -> body

-- | Every variable identifier bound anywhere, closures included.
codeVars :: Code -> [VarId]
codeVars code = case code of
    CLet param value rest -> paramId param : valueVars value ++ codeVars rest
    CLetRec bindings rest -> concat [paramId param : valueVars value | (param, value) <- bindings] ++ codeVars rest
    CJoin _ params rhs body -> map paramId params ++ codeVars rhs ++ codeVars body
    CCase _ alternatives -> concat [binders alternative ++ codeVars (altBody alternative) | alternative <- alternatives]
    CInc _ rest -> codeVars rest
    CDec _ rest -> codeVars rest
    _ -> []
  where
    valueVars value = case value of
        LValClosure params body -> map paramId params ++ codeVars body
        _ -> []
    binders alternative = case alternative of
        AltCtor _ names _ -> names
        _ -> []

codeJoins :: Code -> [JoinId]
codeJoins code = case code of
    CLet _ value rest -> valueJoins value ++ codeJoins rest
    CLetRec bindings rest -> concatMap (valueJoins . snd) bindings ++ codeJoins rest
    CJoin join _ rhs body -> join : codeJoins rhs ++ codeJoins body
    CCase _ alternatives -> concatMap (codeJoins . altBody) alternatives
    CInc _ rest -> codeJoins rest
    CDec _ rest -> codeJoins rest
    _ -> []
  where
    valueJoins value = case value of
        LValClosure _ body -> codeJoins body
        _ -> []

-- | Jumps to a join outside nested closures.
jumpsTo :: JoinId -> Code -> Int
jumpsTo target code = case code of
    CJump join _ -> if join == target then 1 else 0
    CLet _ _ rest -> jumpsTo target rest
    CLetRec _ rest -> jumpsTo target rest
    CJoin _ _ rhs body -> jumpsTo target rhs + jumpsTo target body
    CCase _ alternatives -> sum (map (jumpsTo target . altBody) alternatives)
    CInc _ rest -> jumpsTo target rest
    CDec _ rest -> jumpsTo target rest
    _ -> 0

-- | Whether any jump to the join exists, closures included.
mentionsJoin :: JoinId -> Code -> Bool
mentionsJoin target code = case code of
    CJump join _ -> join == target
    CLet _ value rest -> inValue value || mentionsJoin target rest
    CLetRec bindings rest -> any (inValue . snd) bindings || mentionsJoin target rest
    CJoin _ _ rhs body -> mentionsJoin target rhs || mentionsJoin target body
    CCase _ alternatives -> any (mentionsJoin target . altBody) alternatives
    CInc _ rest -> mentionsJoin target rest
    CDec _ rest -> mentionsJoin target rest
    _ -> False
  where
    inValue value = case value of
        LValClosure _ body -> mentionsJoin target body
        _ -> False

-- | A continuation that only binds values and ends in a case on the join's
-- result, or on the latest binding computed from it. A binding that mentions
-- the current subject becomes the subject; an unrelated binding keeps it.
caseSpine :: VarId -> Code -> Bool
caseSpine = go
  where
    go subject code = case code of
        CLet param value rest -> go (if usesVar subject value then paramId param else subject) rest
        CCase scrutinee _ -> scrutinee == subject
        _ -> False

-- | Whether a value reads the variable in any position.
usesVar :: VarId -> LetVal -> Bool
usesVar v value = case value of
    LValArg argument -> inArgument argument
    LValApp function arguments -> function == v || any inArgument arguments
    LValDirect _ arguments -> any inArgument arguments
    LValPap _ arguments -> any inArgument arguments
    LValCtor _ arguments -> any inArgument arguments
    LValProj _ source -> source == v
    LValPrim _ arguments -> any inArgument arguments
    LValReset source _ -> source == v
    LValReuse token _ arguments -> token == v || any inArgument arguments
    LValClosure _ _ -> False
  where
    inArgument argument = argument == AVar v

rewrite :: Code -> Rewrite Code
rewrite code = case code of
    CLet param value rest -> CLet param <$> rewriteValue value <*> rewrite rest
    CLetRec bindings rest -> CLetRec <$> mapM (\(param, value) -> (,) param <$> rewriteValue value) bindings <*> rewrite rest
    CJoin join params rhs body -> do
        rhs' <- rewrite rhs
        body' <- rewrite body
        case (params, rhs') of
            (_ : _, _) | any (\param -> caseSpine (paramId param) rhs') params -> candidate join params rhs' body'
            _ -> pure (CJoin join params rhs' body')
    CCase scrutinee alternatives -> CCase scrutinee <$> mapM rewriteAlternative alternatives
    CInc v rest -> CInc v <$> rewrite rest
    CDec v rest -> CDec v <$> rewrite rest
    _ -> pure code
  where
    rewriteAlternative alternative = case alternative of
        AltCtor tag binders body -> AltCtor tag binders <$> rewrite body
        AltLit literal body -> AltLit literal <$> rewrite body
        AltDefault body -> AltDefault <$> rewrite body
    rewriteValue value = case value of
        LValClosure params body -> LValClosure params <$> rewrite body
        _ -> pure value

-- | The producer's jumps are replaced when the continuation passes every guard.
candidate :: JoinId -> [Param] -> Code -> Code -> Rewrite Code
candidate join params continuation producer
    | sites == 0 = pure unchanged
    | mentionsJoin join continuation || sites > maxSites || size > maxContinuationSize || sites * perSite > maxInsertedNodes = do
        record mempty{skippedCaseCandidates = 1}
        pure unchanged
    | otherwise = do
        rewritten <- substitute producer
        record (CaseOfCaseStats 1 sites (sites * perSite) 0)
        pure rewritten
  where
    unchanged = CJoin join params continuation producer
    sites = jumpsTo join producer
    size = codeSize continuation
    -- One alias binding per join argument, plus the copied continuation.
    perSite = length params + size
    substitute code = case code of
        CJump target arguments | target == join, length arguments == length params -> do
            fresh <- mapM (\param -> (\v -> param{paramId = v}) <$> freshVar) params
            let renaming = Map.fromList [(paramId old, paramId new) | (old, new) <- zip params fresh]
            copy <- cloneCode renaming Map.empty continuation
            pure (foldr (\(param, argument) rest -> CLet param (LValArg argument) rest) copy (zip fresh arguments))
        CLet param value rest -> CLet param value <$> substitute rest
        CLetRec bindings rest -> CLetRec bindings <$> substitute rest
        CJoin other otherParams rhs body -> CJoin other otherParams <$> substitute rhs <*> substitute body
        CCase scrutinee alternatives -> CCase scrutinee <$> mapM substituteAlternative alternatives
        CInc v rest -> CInc v <$> substitute rest
        CDec v rest -> CDec v <$> substitute rest
        _ -> pure code
    substituteAlternative alternative = case alternative of
        AltCtor tag binders body -> AltCtor tag binders <$> substitute body
        AltLit literal body -> AltLit literal <$> substitute body
        AltDefault body -> AltDefault <$> substitute body

-- | Clones code with fresh binders and joins; free variables and jumps to
-- outer joins are kept.
cloneCode :: Map VarId VarId -> Map JoinId JoinId -> Code -> Rewrite Code
cloneCode = clone
  where
    clone variables joins code = case code of
        CLet param value rest -> do
            value' <- cloneValue variables joins value
            param' <- bind param
            CLet param' value' <$> clone (Map.insert (paramId param) (paramId param') variables) joins rest
        CLetRec bindings rest -> do
            params' <- mapM (bind . fst) bindings
            let variables' = foldr (\(old, new) acc -> Map.insert (paramId old) (paramId new) acc) variables (zip (map fst bindings) params')
            values' <- mapM (cloneValue variables' joins . snd) bindings
            CLetRec (zip params' values') <$> clone variables' joins rest
        CJoin join params rhs body -> do
            join' <- freshJoin
            params' <- mapM bind params
            let joins' = Map.insert join join' joins
                variables' = foldr (\(old, new) acc -> Map.insert (paramId old) (paramId new) acc) variables (zip params params')
            CJoin join' params' <$> clone variables' joins' rhs <*> clone variables joins' body
        CJump join arguments -> pure (CJump (Map.findWithDefault join join joins) (map (renameArg variables) arguments))
        CCase scrutinee alternatives -> CCase (renameVar variables scrutinee) <$> mapM (cloneAlternative variables joins) alternatives
        CReturn argument -> pure (CReturn (renameArg variables argument))
        CTailCall target arguments -> pure (CTailCall target (map (renameArg variables) arguments))
        CInc v rest -> CInc (renameVar variables v) <$> clone variables joins rest
        CDec v rest -> CDec (renameVar variables v) <$> clone variables joins rest
        CUnreachable -> pure CUnreachable
    cloneAlternative variables joins alternative = case alternative of
        AltCtor tag binders body -> do
            binders' <- mapM (const freshVar) binders
            let variables' = foldr (\(old, new) acc -> Map.insert old new acc) variables (zip binders binders')
            AltCtor tag binders' <$> clone variables' joins body
        AltLit literal body -> AltLit literal <$> clone variables joins body
        AltDefault body -> AltDefault <$> clone variables joins body
    cloneValue variables joins value = case value of
        LValArg argument -> pure (LValArg (renameArg variables argument))
        LValApp function arguments -> pure (LValApp (renameVar variables function) (map (renameArg variables) arguments))
        LValDirect target arguments -> pure (LValDirect target (map (renameArg variables) arguments))
        LValPap target arguments -> pure (LValPap target (map (renameArg variables) arguments))
        LValCtor tag arguments -> pure (LValCtor tag (map (renameArg variables) arguments))
        LValProj index source -> pure (LValProj index (renameVar variables source))
        LValPrim operation arguments -> pure (LValPrim operation (map (renameArg variables) arguments))
        LValReset source capacity -> pure (LValReset (renameVar variables source) capacity)
        LValReuse token tag arguments -> pure (LValReuse (renameVar variables token) tag (map (renameArg variables) arguments))
        LValClosure params body -> do
            params' <- mapM bind params
            let variables' = foldr (\(old, new) acc -> Map.insert (paramId old) (paramId new) acc) variables (zip params params')
            LValClosure params' <$> clone variables' joins body
    bind param = (\v -> param{paramId = v}) <$> freshVar

renameVar :: Map VarId VarId -> VarId -> VarId
renameVar variables v = Map.findWithDefault v v variables

renameArg :: Map VarId VarId -> Arg -> Arg
renameArg variables argument = case argument of
    AVar v -> AVar (renameVar variables v)
    _ -> argument
