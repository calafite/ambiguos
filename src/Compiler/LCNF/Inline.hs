-- | One bounded pass of inlining for non-recursive direct and tail calls.
-- Callees are cloned with fresh variable and join identifiers, so the result
-- is capture-free. Calls inside freshly cloned code are left alone, which
-- keeps each pass bounded; the caller budget is a hard limit on sites and on
-- inserted nodes, independent of declaration order.
module Compiler.LCNF.Inline
    ( InlineError (..)
    , InlineStats (..)
    , inlineLCNF
    , codeSize
    ) where

import AST (Identifier)
import Compiler.LCNF
import Compiler.LCNF.Lint (LCNFLintError, lintClosedLCNF)
import Control.Monad.State.Strict (State, get, modify', put, runState)
import Data.Graph (SCC (..), stronglyConnComp)
import qualified Data.Map.Strict as Map
import Data.Map.Strict (Map)
import Data.Set (Set)
import qualified Data.Set as Set

data InlineError
    = InlineInvalid ![LCNFLintError]
    | InlineInvalidOutput ![LCNFLintError]
    deriving (Eq, Show)

data InlineStats = InlineStats
    { inlinedDirectCalls :: !Int
    , inlinedTailCalls :: !Int
    , inlinedNodes :: !Int
    }
    deriving (Eq, Show)

instance Semigroup InlineStats where
    InlineStats a b c <> InlineStats a' b' c' = InlineStats (a + a') (b + b') (c + c')

instance Monoid InlineStats where
    mempty = InlineStats 0 0 0

maxSmallSize, maxSites, maxNodes :: Int
maxSmallSize = 24
maxSites = 8
maxNodes = 256

-- | Size convention: every code node counts one, every case alternative counts
-- one, and a closure body adds its own size.
codeSize :: Code -> Int
codeSize code = case code of
    CLet _ value rest -> 1 + valueSize value + codeSize rest
    CLetRec bindings rest -> 1 + sum (map (valueSize . snd) bindings) + codeSize rest
    CJoin _ _ rhs body -> 1 + codeSize rhs + codeSize body
    CCase _ alternatives -> 1 + sum (map alternativeSize alternatives)
    CInc _ rest -> 1 + codeSize rest
    CDec _ rest -> 1 + codeSize rest
    _ -> 1
  where
    valueSize value = case value of
        LValClosure _ body -> codeSize body
        _ -> 0
    alternativeSize alternative = 1 + codeSize (alternativeBody alternative)

alternativeBody :: Alt -> Code
alternativeBody alternative = case alternative of
    AltCtor _ _ body -> body
    AltLit _ body -> body
    AltDefault body -> body

inlineLCNF :: CModule -> Either InlineError (CModule, InlineStats)
inlineLCNF cmodule = do
    either (Left . InlineInvalid) Right (lintClosedLCNF cmodule)
    let recursive = recursiveDeclarations cmodule
        results = Map.map (inlineDeclaration cmodule recursive) (cmoduleDeclarations cmodule)
        result = cmodule{cmoduleDeclarations = Map.map fst results}
    either (Left . InlineInvalidOutput) Right (lintClosedLCNF result)
    pure (result, mconcat (map snd (Map.elems results)))

callTargets :: Code -> [Identifier]
callTargets code = case code of
    CLet _ value rest -> valueTargets value ++ callTargets rest
    CLetRec bindings rest -> concatMap (valueTargets . snd) bindings ++ callTargets rest
    CJoin _ _ rhs body -> callTargets rhs ++ callTargets body
    CJump _ arguments -> argsTargets arguments
    CCase _ alternatives -> concatMap (callTargets . alternativeBody) alternatives
    CInc _ rest -> callTargets rest
    CDec _ rest -> callTargets rest
    CReturn argument -> argTargets argument
    CTailCall target arguments -> target : argsTargets arguments
    CUnreachable -> []
  where
    argTargets argument = case argument of
        AGlobal target -> [target]
        _ -> []
    argsTargets = concatMap argTargets
    valueTargets value = case value of
        LValArg argument -> argTargets argument
        LValApp _ arguments -> argsTargets arguments
        LValDirect target arguments -> target : argsTargets arguments
        LValPap target arguments -> target : argsTargets arguments
        LValClosure _ body -> callTargets body
        LValCtor _ arguments -> argsTargets arguments
        LValPrim _ arguments -> argsTargets arguments
        LValReuse _ _ arguments -> argsTargets arguments
        LValProj _ _ -> []
        LValReset _ _ -> []

-- | Declarations on a call cycle, self edges included.
recursiveDeclarations :: CModule -> Set Identifier
recursiveDeclarations cmodule =
    Set.union
        ( Set.fromList
            [ funName declaration
            | CyclicSCC members <- stronglyConnComp [(declaration, funName declaration, callTargets (funBody declaration)) | declaration <- Map.elems (cmoduleDeclarations cmodule)]
            , declaration <- members
            ]
        )
        (Set.fromList [funName declaration | declaration <- Map.elems (cmoduleDeclarations cmodule), hasSelfLoopJoin (funBody declaration)])

hasSelfLoopJoin :: Code -> Bool
hasSelfLoopJoin code = case code of
    CLet _ value rest -> hasSelfLoopVal value || hasSelfLoopJoin rest
    CLetRec bindings rest -> any (hasSelfLoopVal . snd) bindings || hasSelfLoopJoin rest
    CJoin joinId _ rhs body -> jumpsTo joinId rhs || hasSelfLoopJoin rhs || hasSelfLoopJoin body
    CCase _ alternatives -> any (hasSelfLoopJoin . alternativeBody) alternatives
    CInc _ rest -> hasSelfLoopJoin rest
    CDec _ rest -> hasSelfLoopJoin rest
    _ -> False
  where
    hasSelfLoopVal value = case value of
        LValClosure _ body -> hasSelfLoopJoin body
        _ -> False

    jumpsTo joinId inner = case inner of
        CLet _ value rest -> jumpsToVal joinId value || jumpsTo joinId rest
        CLetRec bindings rest -> any (jumpsToVal joinId . snd) bindings || jumpsTo joinId rest
        CJoin _ _ rhs body -> jumpsTo joinId rhs || jumpsTo joinId body
        CJump target _ -> target == joinId
        CCase _ alternatives -> any (jumpsTo joinId . alternativeBody) alternatives
        CInc _ rest -> jumpsTo joinId rest
        CDec _ rest -> jumpsTo joinId rest
        _ -> False

    jumpsToVal joinId value = case value of
        LValClosure _ body -> jumpsTo joinId body
        _ -> False

data Gen = Gen
    { genVar :: !Int
    , genJoin :: !Int
    , genSites :: !Int
    , genNodes :: !Int
    , genStats :: !InlineStats
    }

type Inline = State Gen

fresh :: Inline VarId
fresh = do
    state <- get
    put state{genVar = genVar state + 1}
    pure (VarId (genVar state))

freshJoin :: Inline JoinId
freshJoin = do
    state <- get
    put state{genJoin = genJoin state + 1}
    pure (JoinId (genJoin state))

inlineDeclaration :: CModule -> Set Identifier -> FunDecl -> (FunDecl, InlineStats)
inlineDeclaration cmodule recursive declaration =
    let start = Gen (1 + maximum (0 : map unVarId (varIds declaration))) (1 + maximum (-1 : map unJoinId (joinIds (funBody declaration)))) 0 0 mempty
        (body, final) = runState (rewrite cmodule recursive (funName declaration) (funBody declaration)) start
     in (declaration{funBody = body}, genStats final)

varIds :: FunDecl -> [VarId]
varIds declaration = map paramId (funParams declaration) ++ codeVars (funBody declaration)

codeVars :: Code -> [VarId]
codeVars code = case code of
    CLet param value rest -> paramId param : valueVars value ++ codeVars rest
    CLetRec bindings rest -> concat [paramId param : valueVars value | (param, value) <- bindings] ++ codeVars rest
    CJoin _ params rhs body -> map paramId params ++ codeVars rhs ++ codeVars body
    CCase _ alternatives -> concatMap alternativeVars alternatives
    CInc _ rest -> codeVars rest
    CDec _ rest -> codeVars rest
    _ -> []
  where
    valueVars value = case value of
        LValClosure params body -> map paramId params ++ codeVars body
        _ -> []
    alternativeVars alternative = case alternative of
        AltCtor _ binders body -> binders ++ codeVars body
        AltLit _ body -> codeVars body
        AltDefault body -> codeVars body

joinIds :: Code -> [JoinId]
joinIds code = case code of
    CLet _ value rest -> valueJoins value ++ joinIds rest
    CLetRec bindings rest -> concatMap (valueJoins . snd) bindings ++ joinIds rest
    CJoin join _ rhs body -> join : joinIds rhs ++ joinIds body
    CCase _ alternatives -> concatMap (joinIds . alternativeBody) alternatives
    CInc _ rest -> joinIds rest
    CDec _ rest -> joinIds rest
    _ -> []
  where
    valueJoins value = case value of
        LValClosure _ body -> joinIds body
        _ -> []

-- | A callee that may be inlined at a call with this many arguments.
candidate :: CModule -> Set Identifier -> Identifier -> Identifier -> Int -> Maybe FunDecl
candidate cmodule recursive current target arity = do
    declaration <- Map.lookup target (cmoduleDeclarations cmodule)
    let eligible = case funInline declaration of
            Always -> True
            Small -> codeSize (funBody declaration) <= maxSmallSize
            _ -> False
    if target /= current && Set.notMember target recursive && eligible && length (funParams declaration) == arity
        then Just declaration
        else Nothing

-- | Reserves budget for one inlined site, or refuses it.
reserve :: Int -> Inline Bool
reserve cost = do
    state <- get
    if genSites state + 1 <= maxSites && genNodes state + cost <= maxNodes
        then do
            put state{genSites = genSites state + 1, genNodes = genNodes state + cost}
            pure True
        else pure False

record :: InlineStats -> Int -> Inline ()
record update cost = modify' (\state -> state{genStats = genStats state <> update <> InlineStats 0 0 cost})

-- | Nodes a tail call site inserts: parameter aliases and the cloned body.
tailCost :: FunDecl -> Int
tailCost callee = length (funParams callee) + codeSize (funBody callee)

-- | Nodes a direct call site inserts. Each tail call of the callee becomes a
-- direct call feeding the continuation, one node more than before.
directCost :: FunDecl -> Int
directCost callee = tailCost callee + (if straightLine (funBody callee) then 0 else tailTerminals (funBody callee))

-- | Tail calls outside nested closures.
tailTerminals :: Code -> Int
tailTerminals code = case code of
    CLet _ _ rest -> tailTerminals rest
    CLetRec _ rest -> tailTerminals rest
    CJoin _ _ rhs body -> tailTerminals rhs + tailTerminals body
    CCase _ alternatives -> sum (map (tailTerminals . alternativeBody) alternatives)
    CInc _ rest -> tailTerminals rest
    CDec _ rest -> tailTerminals rest
    CTailCall _ _ -> 1
    _ -> 0

rewrite :: CModule -> Set Identifier -> Identifier -> Code -> Inline Code
rewrite cmodule recursive current = go
  where
    go code = case code of
        CLet param value rest -> case value of
            LValDirect target arguments
                | Just callee <- candidate cmodule recursive current target (length arguments) -> do
                    allowed <- reserve (directCost callee)
                    if allowed
                        then do
                            record (InlineStats 1 0 0) (directCost callee)
                            inlineDirect callee param arguments (go rest)
                        else CLet param value <$> go rest
            _ -> CLet param <$> rewriteValue value <*> go rest
        CLetRec bindings rest -> CLetRec <$> mapM (\(param, value) -> (,) param <$> rewriteValue value) bindings <*> go rest
        CJoin join params rhs body -> CJoin join params <$> go rhs <*> go body
        CCase scrutinee alternatives -> CCase scrutinee <$> mapM alternative alternatives
        CInc v rest -> CInc v <$> go rest
        CDec v rest -> CDec v <$> go rest
        CTailCall target arguments
            | Just callee <- candidate cmodule recursive current target (length arguments) -> do
                allowed <- reserve (tailCost callee)
                if allowed
                    then do
                        record (InlineStats 0 1 0) (tailCost callee)
                        inlineTail callee arguments
                    else pure code
        _ -> pure code
    alternative alt = case alt of
        AltCtor tag binders body -> AltCtor tag binders <$> go body
        AltLit literal body -> AltLit literal <$> go body
        AltDefault body -> AltDefault <$> go body
    rewriteValue value = case value of
        LValClosure params body -> LValClosure params <$> go body
        _ -> pure value

-- | Binds fresh copies of the callee's parameters to the actual arguments.
entry :: FunDecl -> [Arg] -> Inline (Map VarId VarId, Code -> Code)
entry callee arguments = do
    params <- mapM (\param -> (\v -> param{paramId = v}) <$> fresh) (funParams callee)
    let renaming = Map.fromList (zip (map paramId (funParams callee)) (map paramId params))
        wrap inner = foldr (\(param, argument) acc -> CLet param (LValArg argument) acc) inner (zip params arguments)
    pure (renaming, wrap)

inlineTail :: FunDecl -> [Arg] -> Inline Code
inlineTail callee arguments = do
    (renaming, wrap) <- entry callee arguments
    body <- cloneCode renaming Map.empty Nothing (funBody callee)
    pure (wrap body)

inlineDirect :: FunDecl -> Param -> [Arg] -> Inline Code -> Inline Code
inlineDirect callee result arguments continue = do
    (renaming, wrap) <- entry callee arguments
    if straightLine (funBody callee)
        then do
            body <- cloneCode renaming Map.empty Nothing (funBody callee)
            rest <- continue
            pure (wrap (replaceReturn (\argument -> CLet result (LValArg argument) rest) body))
        else if not (hasReturn (funBody callee))
            then do
                body <- cloneCode renaming Map.empty Nothing (funBody callee)
                pure (wrap body)
            else do
                continuation <- freshJoin
                body <- cloneCode renaming Map.empty (Just (continuation, funRetRep callee)) (funBody callee)
                rest <- continue
                pure (CJoin continuation [result] rest (wrap body))

hasReturn :: Code -> Bool
hasReturn code = case code of
    CLet _ _ rest -> hasReturn rest
    CLetRec _ rest -> hasReturn rest
    CJoin _ _ rhs body -> hasReturn rhs || hasReturn body
    CCase _ alternatives -> any (hasReturn . alternativeBody) alternatives
    CInc _ rest -> hasReturn rest
    CDec _ rest -> hasReturn rest
    CReturn _ -> True
    CTailCall _ _ -> True
    _ -> False

-- | A body that is a plain chain of lets ending in one return needs no join.
straightLine :: Code -> Bool
straightLine code = case code of
    CLet _ (LValClosure _ _) _ -> False
    CLet _ _ rest -> straightLine rest
    CReturn _ -> True
    _ -> False

replaceReturn :: (Arg -> Code) -> Code -> Code
replaceReturn build code = case code of
    CLet param value rest -> CLet param value (replaceReturn build rest)
    CReturn argument -> build argument
    _ -> code

-- | Clones code with fresh binders. Returns become jumps to the continuation
-- when one is given.
cloneCode :: Map VarId VarId -> Map JoinId JoinId -> Maybe (JoinId, Rep) -> Code -> Inline Code
cloneCode = \variables joins continuation code -> clone variables joins continuation code
  where
    clone variables joins continuation code = case code of
        CLet param value rest -> do
            value' <- cloneValue variables joins value
            param' <- bind param
            CLet param' value' <$> clone (Map.insert (paramId param) (paramId param') variables) joins continuation rest
        CLetRec bindings rest -> do
            params' <- mapM (bind . fst) bindings
            let variables' = foldr (\(old, new) acc -> Map.insert (paramId old) (paramId new) acc) variables (zip (map fst bindings) params')
            values' <- mapM (cloneValue variables' joins . snd) bindings
            CLetRec (zip params' values') <$> clone variables' joins continuation rest
        CJoin join params rhs body -> do
            join' <- freshJoin
            params' <- mapM bind params
            let joins' = Map.insert join join' joins
                variables' = foldr (\(old, new) acc -> Map.insert (paramId old) (paramId new) acc) variables (zip params params')
            rhs' <- clone variables' joins' continuation rhs
            body' <- clone variables joins' continuation body
            pure (CJoin join' params' rhs' body')
        CJump join arguments -> pure (CJump (Map.findWithDefault join join joins) (map (renameArg variables) arguments))
        CCase scrutinee alternatives -> CCase (renameVar variables scrutinee) <$> mapM (cloneAlternative variables joins continuation) alternatives
        CReturn argument -> pure $ case continuation of
            Just (join, _) -> CJump join [renameArg variables argument]
            Nothing -> CReturn (renameArg variables argument)
        CTailCall target arguments -> case continuation of
            Just (join, rep) -> do
                result <- fresh
                pure (CLet (Param result rep False) (LValDirect target (map (renameArg variables) arguments)) (CJump join [AVar result]))
            Nothing -> pure (CTailCall target (map (renameArg variables) arguments))
        CInc v rest -> CInc (renameVar variables v) <$> clone variables joins continuation rest
        CDec v rest -> CDec (renameVar variables v) <$> clone variables joins continuation rest
        CUnreachable -> pure CUnreachable
    cloneAlternative variables joins continuation alt = case alt of
        AltCtor tag binders body -> do
            binders' <- mapM (const fresh) binders
            let variables' = foldr (\(old, new) acc -> Map.insert old new acc) variables (zip binders binders')
            AltCtor tag binders' <$> clone variables' joins continuation body
        AltLit literal body -> AltLit literal <$> clone variables joins continuation body
        AltDefault body -> AltDefault <$> clone variables joins continuation body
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
            LValClosure params' <$> clone variables' joins Nothing body
    bind param = (\v -> param{paramId = v}) <$> fresh

renameVar :: Map VarId VarId -> VarId -> VarId
renameVar variables v = Map.findWithDefault v v variables

renameArg :: Map VarId VarId -> Arg -> Arg
renameArg variables argument = case argument of
    AVar v -> AVar (renameVar variables v)
    _ -> argument
