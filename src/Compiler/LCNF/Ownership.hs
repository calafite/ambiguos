-- | Borrow inference: decides, for every function parameter and join
-- parameter of a closed, call-prepared module, whether the callee needs to own
-- its argument. A parameter is owned exactly when some path consumes it (or
-- anything aliasing it) by returning it, storing it, passing it to an unknown
-- callee, or passing it to a parameter that is itself owned. Everything else
-- stays borrowed. The result is the least fixed point over the whole module.
module Compiler.LCNF.Ownership
    ( OwnershipError (..)
    , inferBorrowing
    , insertReferenceCounts
    ) where

import AST (Identifier, Literal (..), PrimOp (..))
import Compiler.LCNF
import Compiler.LCNF.ClosureConvert (freeVariablesCode)
import Compiler.LCNF.Lint (LCNFLintError, lintClosedLCNF)
import Compiler.LCNF.RC (RCLintError, lintRC)
import Compiler.LCNF.Reuse (reuseConstructors, reusableAlternative)
import Compiler.LIR (LPrimOp (..))
import Control.Monad.State.Strict (State, evalState, get, put)
import qualified Data.Map.Strict as Map
import Data.Map.Strict (Map)
import Data.Set (Set)
import qualified Data.Set as Set

data Owner
    = FunctionOwner !Identifier !Int
    | JoinOwner !Identifier !JoinId !Int
    deriving (Eq, Ord, Show)

type Demands = Set Owner

type Aliases = Map VarId (Set Owner)

inferBorrowing :: CModule -> Either [LCNFLintError] CModule
inferBorrowing cmodule = do
    lintClosedLCNF cmodule
    let demands = fixedPoint cmodule Set.empty
    pure cmodule{cmoduleDeclarations = Map.map (rewriteDeclaration demands) (cmoduleDeclarations cmodule)}

fixedPoint :: CModule -> Demands -> Demands
fixedPoint cmodule demands =
    let tailOwners = Map.map boxedOwners (cmoduleDeclarations cmodule)
        next = Set.unions (demands : map (analyzeDeclaration tailOwners demands) (Map.elems (cmoduleDeclarations cmodule)))
     in if next == demands then demands else fixedPoint cmodule next

analyzeDeclaration :: Map Identifier (Set Owner) -> Demands -> FunDecl -> Demands
analyzeDeclaration tailOwners demands declaration =
    analyzeCode tailOwners demands (funName declaration) entry (funBody declaration)
  where
    entry = Map.fromList [(paramId param, ownerSet param (FunctionOwner (funName declaration) index)) | (index, param) <- zip [0 ..] (funParams declaration)]

-- | The owners of every boxed parameter of a declaration.
boxedOwners :: FunDecl -> Set Owner
boxedOwners declaration =
    Set.unions [ownerSet param (FunctionOwner (funName declaration) index) | (index, param) <- zip [0 ..] (funParams declaration)]

-- | The owners newly demanded by a piece of code.
analyzeCode :: Map Identifier (Set Owner) -> Demands -> Identifier -> Aliases -> Code -> Demands
analyzeCode tailOwners demands name = go
  where
    go aliases code = case code of
        CLet param value rest ->
            let (consumed, aliasOwners) = analyzeValue aliases value
             in Set.union consumed (go (Map.insert (paramId param) aliasOwners aliases) rest)
        CLetRec bindings rest ->
            let inner = foldr (\(param, _) acc -> Map.insert (paramId param) Set.empty acc) aliases bindings
             in Set.unions (go inner rest : [fst (analyzeValue inner value) | (_, value) <- bindings])
        CJoin join params rhs body ->
            let joinAliases = foldr (\(index, param) acc -> Map.insert (paramId param) (ownerSet param (JoinOwner name join index)) acc) aliases (zip [0 ..] params)
                -- A join always owns its boxed parameters. A call returns, so a
                -- borrowed argument stays alive in the caller; a jump never comes
                -- back, so the predecessor's scope cannot keep a value alive for
                -- the join, and one flag cannot describe mixed incoming edges.
                joinDemands = Set.unions [ownerSet param (JoinOwner name join index) | (index, param) <- zip [0 ..] params]
             in Set.unions [joinDemands, go joinAliases rhs, go aliases body]
        CJump join arguments -> consumeWhere aliases (\index -> JoinOwner name join index) arguments
        -- A scrutinee a branch could reuse must be owned, or the reuse pass
        -- (which only reuses owned blocks) could never fire.
        CCase scrutinee alternatives ->
            Set.unions
                ( (if any (reusableAlternative scrutinee) alternatives then variableOwners aliases scrutinee else Set.empty)
                    : map (alternative aliases) alternatives
                )
        CInc _ rest -> go aliases rest
        CDec _ rest -> go aliases rest
        CReturn argument -> owners aliases argument
        -- A returning call lets the caller release a borrowed argument
        -- afterwards. A tail call has no such point, so every boxed parameter
        -- of its target is owned and the arguments are handed over.
        CTailCall target arguments ->
            let forced = Map.findWithDefault Set.empty target tailOwners
             in Set.union forced (consumeIn (Set.union demands forced) aliases (FunctionOwner target) arguments)
        CUnreachable -> Set.empty
    alternative aliases alt = case alt of
        AltCtor _ binders body -> go (foldr (\binder acc -> Map.insert binder Set.empty acc) aliases binders) body
        AltLit _ body -> go aliases body
        AltDefault body -> go aliases body
    -- (owners consumed by the value, owners the bound variable aliases)
    analyzeValue aliases value = case value of
        LValArg argument -> (Set.empty, owners aliases argument)
        LValApp _ arguments -> (Set.unions (map (owners aliases) arguments), Set.empty)
        LValDirect target arguments -> (consumeWhere aliases (FunctionOwner target) arguments, Set.empty)
        LValPap _ arguments -> (Set.unions (map (owners aliases) arguments), Set.empty)
        LValCtor _ arguments -> (Set.unions (map (owners aliases) arguments), Set.empty)
        LValReuse token _ arguments -> (Set.unions (variableOwners aliases token : map (owners aliases) arguments), Set.empty)
        LValReset source _ -> (variableOwners aliases source, Set.empty)
        LValClosure params body ->
            (go (foldr (\param acc -> Map.insert (paramId param) Set.empty acc) aliases params) body, Set.empty)
        LValProj _ _ -> (Set.empty, Set.empty)
        -- An array update consumes the array and the replacement; the index is borrowed.
        LValPrim (LPrimPure ArraySet) [array, _, replacement] -> (Set.union (owners aliases array) (owners aliases replacement), Set.empty)
        LValPrim _ _ -> (Set.empty, Set.empty)
    -- Only arguments passed to a parameter that is currently owned are consumed.
    consumeWhere = consumeIn demands
    consumeIn current aliases ownerAt arguments =
        Set.unions [owners aliases argument | (index, argument) <- zip [0 ..] arguments, Set.member (ownerAt index) current]

-- | Only boxed values carry ownership; erased and unboxed ones never do.
ownerSet :: Param -> Owner -> Set Owner
ownerSet param owner = if paramRep param == RBoxed then Set.singleton owner else Set.empty

owners :: Aliases -> Arg -> Set Owner
owners aliases argument = case argument of
    AVar v -> variableOwners aliases v
    _ -> Set.empty

variableOwners :: Aliases -> VarId -> Set Owner
variableOwners aliases v = Map.findWithDefault Set.empty v aliases

rewriteDeclaration :: Demands -> FunDecl -> FunDecl
rewriteDeclaration demands declaration =
    declaration
        { funParams = [setBorrowed (not (Set.member (FunctionOwner name index) demands)) param | (index, param) <- zip [0 ..] (funParams declaration)]
        , funBody = rewriteCode demands name (funBody declaration)
        }
  where
    name = funName declaration

setBorrowed :: Bool -> Param -> Param
setBorrowed borrowed param = param{paramBorrowed = paramRep param /= RBoxed || borrowed}

rewriteCode :: Demands -> Identifier -> Code -> Code
rewriteCode demands name = go
  where
    go code = case code of
        CLet param value rest -> CLet param (rewriteValue value) (go rest)
        CLetRec bindings rest -> CLetRec [(param, rewriteValue value) | (param, value) <- bindings] (go rest)
        CJoin join params rhs body ->
            CJoin join [setBorrowed (not (Set.member (JoinOwner name join index) demands)) param | (index, param) <- zip [0 ..] params] (go rhs) (go body)
        CCase scrutinee alternatives -> CCase scrutinee (map alternative alternatives)
        CInc v rest -> CInc v (go rest)
        CDec v rest -> CDec v (go rest)
        _ -> code
    alternative alt = case alt of
        AltCtor tag binders body -> AltCtor tag binders (go body)
        AltLit literal body -> AltLit literal (go body)
        AltDefault body -> AltDefault (go body)
    rewriteValue value = case value of
        LValClosure params body -> LValClosure params (go body)
        _ -> value

data OwnershipError
    = OwnershipInvalid ![LCNFLintError]
    | OwnershipAlreadyAnnotated !Identifier
    | OwnershipRCInvalid ![RCLintError]
    deriving (Eq, Show)

-- | Reference counting that retains by default and moves at last use. Every
-- owned variable is released when its scope exits (a terminal, or a jump that
-- leaves the scope) unless a consuming use is its last: then its own reference
-- is handed over, and every other consuming use takes a fresh reference. Heap
-- literals are bound to variables first so they can be released. The input must be closed,
-- call-prepared and free of reference counts.
insertReferenceCounts :: CModule -> Either OwnershipError CModule
insertReferenceCounts cmodule = do
    case [funName declaration | declaration <- Map.elems (cmoduleDeclarations cmodule), hasReferenceCounts (funBody declaration)] of
        name : _ -> Left (OwnershipAlreadyAnnotated name)
        [] -> Right ()
    inferred <- either (Left . OwnershipInvalid) Right (inferBorrowing cmodule)
    let reused = reuseConstructors inferred
        counted = reused{cmoduleDeclarations = Map.map (countDeclaration reused) (cmoduleDeclarations reused)}
    either (Left . OwnershipInvalid) Right (lintClosedLCNF counted)
    either (Left . OwnershipRCInvalid) Right (lintRC counted)
    pure counted

hasReferenceCounts :: Code -> Bool
hasReferenceCounts code = case code of
    CInc _ _ -> True
    CDec _ _ -> True
    CLet _ value rest -> valueHas value || hasReferenceCounts rest
    CLetRec bindings rest -> any (valueHas . snd) bindings || hasReferenceCounts rest
    CJoin _ _ rhs body -> hasReferenceCounts rhs || hasReferenceCounts body
    CCase _ alternatives -> any (hasReferenceCounts . altCode) alternatives
    _ -> False
  where
    valueHas value = case value of
        LValClosure _ body -> hasReferenceCounts body
        _ -> False

altCode :: Alt -> Code
altCode alternative = case alternative of
    AltCtor _ _ body -> body
    AltLit _ body -> body
    AltDefault body -> body

countDeclaration :: CModule -> FunDecl -> FunDecl
countDeclaration cmodule declaration =
    declaration{funBody = insertCounts cmodule entry materialized}
  where
    params = funParams declaration
    firstFresh = 1 + maximum (0 : map unVarId (map paramId params ++ binderVarIds (funBody declaration)))
    materialized = evalState (materializeLiterals (funBody declaration)) firstFresh
    entry =
        CountEnv
            { envBoxed = Set.fromList [paramId param | param <- params, paramRep param == RBoxed]
            , envOwned = Set.fromList [paramId param | param <- params, paramRep param == RBoxed, not (paramBorrowed param)]
            , envJoins = Map.empty
            }

binderVarIds :: Code -> [VarId]
binderVarIds code = case code of
    CLet param value rest -> paramId param : valueIds value ++ binderVarIds rest
    CLetRec bindings rest -> concat [paramId param : valueIds value | (param, value) <- bindings] ++ binderVarIds rest
    CJoin _ params rhs body -> map paramId params ++ binderVarIds rhs ++ binderVarIds body
    CCase _ alternatives -> concatMap alternativeIds alternatives
    CInc _ rest -> binderVarIds rest
    CDec _ rest -> binderVarIds rest
    _ -> []
  where
    valueIds value = case value of
        LValClosure params body -> map paramId params ++ binderVarIds body
        _ -> []
    alternativeIds alternative = case alternative of
        AltCtor _ binders body -> binders ++ binderVarIds body
        AltLit _ body -> binderVarIds body
        AltDefault body -> binderVarIds body

-- | Literals that allocate at run time: floats, strings and big integers.
isHeapLiteral :: Arg -> Bool
isHeapLiteral argument = case argument of
    ALit (LitFloat _) -> True
    ALit (LitString _) -> True
    ALit (LitInt n) -> n < -(2 ^ (62 :: Int)) || n > 2 ^ (62 :: Int) - 1
    _ -> False

type Fresh = State Int

-- | Binds each heap literal in an argument list to a fresh boxed variable.
bindLiterals :: [Arg] -> Fresh ([(Param, Arg)], [Arg])
bindLiterals arguments = do
    results <- mapM bind arguments
    pure (concatMap fst results, map snd results)
  where
    bind :: Arg -> Fresh ([(Param, Arg)], Arg)
    bind argument
        | isHeapLiteral argument = do
            next <- get
            put (next + 1)
            let param = Param (VarId next) RBoxed False
            pure ([(param, argument)], AVar (VarId next))
        | otherwise = pure ([], argument)

withBindings :: [(Param, Arg)] -> Code -> Code
withBindings bindings code = foldr (\(param, literal) inner -> CLet param (LValArg literal) inner) code bindings

materializeLiterals :: Code -> Fresh Code
materializeLiterals code = case code of
    CLet param value rest -> do
        (bindings, value') <- materializeValue value
        rest' <- materializeLiterals rest
        pure (withBindings bindings (CLet param value' rest'))
    CLetRec bindings rest -> CLetRec bindings <$> materializeLiterals rest
    CJoin join params rhs body -> CJoin join params <$> materializeLiterals rhs <*> materializeLiterals body
    CJump join arguments -> do
        (bindings, arguments') <- bindLiterals arguments
        pure (withBindings bindings (CJump join arguments'))
    CCase scrutinee alternatives -> CCase scrutinee <$> mapM (materializeAlternative) alternatives
    CReturn argument -> do
        (bindings, arguments') <- bindLiterals [argument]
        pure (withBindings bindings (CReturn (head' arguments' argument)))
    CTailCall target arguments -> do
        (bindings, arguments') <- bindLiterals arguments
        pure (withBindings bindings (CTailCall target arguments'))
    CInc v rest -> CInc v <$> materializeLiterals rest
    CDec v rest -> CDec v <$> materializeLiterals rest
    CUnreachable -> pure CUnreachable
  where
    head' arguments fallback = case arguments of
        argument : _ -> argument
        [] -> fallback
    materializeAlternative alternative = case alternative of
        AltCtor tag binders body -> AltCtor tag binders <$> materializeLiterals body
        AltLit literal body -> AltLit literal <$> materializeLiterals body
        AltDefault body -> AltDefault <$> materializeLiterals body

materializeValue :: LetVal -> Fresh ([(Param, Arg)], LetVal)
materializeValue value = case value of
    LValApp function arguments -> rebuild arguments (LValApp function)
    LValDirect target arguments -> rebuild arguments (LValDirect target)
    LValPap target arguments -> rebuild arguments (LValPap target)
    LValCtor tag arguments -> rebuild arguments (LValCtor tag)
    LValPrim operation arguments -> rebuild arguments (LValPrim operation)
    LValReuse token tag arguments -> rebuild arguments (LValReuse token tag)
    _ -> pure ([], value)
  where
    rebuild arguments build = do
        (bindings, arguments') <- bindLiterals arguments
        pure (bindings, build arguments')

data CountEnv = CountEnv
    { envBoxed :: !(Set VarId)
    , envOwned :: !(Set VarId)
    , envJoins :: !(Map JoinId (Set VarId, [Bool]))
    }

insertCounts :: CModule -> CountEnv -> Code -> Code
insertCounts cmodule = go
  where
    declarations = cmoduleDeclarations cmodule
    ownedAt target index = case Map.lookup target declarations of
        Just declaration -> case drop index (funParams declaration) of
            param : _ -> paramRep param == RBoxed && not (paramBorrowed param)
            [] -> False
        Nothing -> False
    -- Variables whose reference is handed over, in argument order.
    consumed value = case value of
        LValArg (AVar v) -> [v]
        LValApp _ arguments -> [v | AVar v <- arguments]
        LValDirect target arguments -> [v | (index, AVar v) <- zip [0 ..] arguments, ownedAt target index]
        LValPap _ arguments -> [v | AVar v <- arguments]
        LValCtor _ arguments -> [v | AVar v <- arguments]
        LValReuse _ _ arguments -> [v | AVar v <- arguments]
        LValPrim (LPrimPure ArraySet) arguments -> [v | (index, AVar v) <- zip [0 :: Int ..] arguments, index /= 1]
        _ -> []
    increments vars code = foldr CInc code vars
    decrements owned code = foldr CDec code (Set.toAscList owned)
    -- Hands each owned, unprotected variable's own reference to its rightmost
    -- consuming occurrence; every other occurrence takes a fresh reference.
    plan env protected vars =
        let occurrences = zip [0 :: Int ..] [v | v <- vars, Set.member v (envBoxed env)]
            movable v = Set.member v (envOwned env) && Set.notMember v protected
            rightmost = Map.fromListWith max [(v, index) | (index, v) <- occurrences, movable v]
            incs = [v | (index, v) <- occurrences, Map.lookup v rightmost /= Just index]
         in (incs, env{envOwned = Set.difference (envOwned env) (Map.keysSet rightmost)})
    preservedByJoins env = Set.unions [preserved | (preserved, _) <- Map.elems (envJoins env)]
    bindResult param env =
        if paramRep param == RBoxed
            then env{envBoxed = Set.insert (paramId param) (envBoxed env), envOwned = Set.insert (paramId param) (envOwned env)}
            else env
    go env code = case code of
        CLet param value rest ->
            let live = Set.unions [freeVariablesCode rest, preservedByJoins env, borrowedOperands value]
             in case value of
                    LValReset source _ ->
                        CLet param value (go (bindResult param env{envOwned = Set.delete source (envOwned env)}) rest)
                    LValReuse token _ _ ->
                        let moved = env{envOwned = Set.delete token (envOwned env)}
                            (incs, after) = plan moved live (consumed value)
                         in increments incs (CLet param value (go (bindResult param after) rest))
                    _ ->
                        let (incs, after) = plan env live (consumed value)
                         in increments incs (CLet param value (go (bindResult param after) rest))
        CLetRec bindings rest -> CLetRec bindings (go env rest)
        CJoin join params rhs body ->
            let preserved = envOwned env
                boxedFlags = [paramRep param == RBoxed | param <- params]
                ownedParams = Set.fromList [paramId param | param <- params, paramRep param == RBoxed]
                joined = env{envJoins = Map.insert join (preserved, boxedFlags) (envJoins env)}
                rhsEnv = joined{envBoxed = Set.union (envBoxed env) ownedParams, envOwned = Set.union preserved ownedParams}
             in CJoin join params (go rhsEnv rhs) (go joined body)
        CJump join arguments -> case Map.lookup join (envJoins env) of
            Nothing -> code
            Just (preserved, flags) ->
                let handed = [v | (flag, AVar v) <- zip flags arguments, flag]
                    (incs, after) = plan env preserved handed
                 in increments incs (decrements (Set.difference (envOwned after) preserved) code)
        CCase scrutinee alternatives -> CCase scrutinee (map (alternative env) alternatives)
        CReturn argument ->
            let (incs, after) = plan env Set.empty [v | AVar v <- [argument]]
             in increments incs (decrements (envOwned after) code)
        CTailCall target arguments ->
            let borrowed = Set.fromList [v | (index, AVar v) <- zip [0 ..] arguments, not (ownedAt target index)]
                (incs, after) = plan env borrowed [v | (index, AVar v) <- zip [0 ..] arguments, ownedAt target index]
             in increments incs (decrements (envOwned after) code)
        CUnreachable -> decrements (envOwned env) code
        CInc v rest -> CInc v (go env rest)
        CDec v rest -> CDec v (go env rest)
    borrowedOperands value = case value of
        LValApp function _ -> Set.singleton function
        LValDirect target arguments ->
            Set.fromList [v | (index, AVar v) <- zip [0 ..] arguments, not (ownedAt target index)]
        LValProj _ source -> Set.singleton source
        LValPrim (LPrimPure ArraySet) arguments ->
            Set.fromList [v | (index, AVar v) <- zip [0 :: Int ..] arguments, index == 1]
        LValPrim _ arguments -> Set.fromList [v | AVar v <- arguments]
        _ -> Set.empty
    alternative env alt = case alt of
        AltCtor tag binders body ->
            let bound = Set.fromList binders
             in AltCtor tag binders (go env{envBoxed = Set.union (envBoxed env) bound, envOwned = Set.union (envOwned env) bound} body)
        AltLit literal body -> AltLit literal (go env body)
        AltDefault body -> AltDefault (go env body)
