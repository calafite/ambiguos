-- | An independent verifier for reference-counted closed LCNF. It does not
-- compare against the shape the insertion pass emits: it tracks, per variable,
-- whether it is an external borrow and how many references the function
-- itself owns, and accepts any sequence of inc, dec and moves that keeps every
-- use available and every path balanced.
module Compiler.LCNF.RC
    ( RCLintError (..)
    , lintRC
    ) where

import AST (Identifier, PrimOp (..))
import Compiler.LCNF
import Compiler.LCNF.Lint (LCNFLintError, lintClosedLCNF)
import Compiler.LIR (LPrimOp (..))
import qualified Data.Map.Strict as Map
import Data.Map.Strict (Map)

-- | 'RCJumpBalance' lists the owned references expected by the join (those
-- alive where it was defined) and then the ones actually owned at the jump.
data RCLintError
    = RCStructural !LCNFLintError
    | RCUseAfterConsume !Identifier !VarId
    | RCConsumeWithoutOwnership !Identifier !VarId
    | RCDecrementWithoutOwnership !Identifier !VarId
    | RCCountNonBoxed !Identifier !VarId !Rep
    | RCLeakedReferences !Identifier ![(VarId, Int)]
    | RCJumpBalance !Identifier !JoinId ![(VarId, Int)] ![(VarId, Int)]
    | RCBorrowedJoinParameter !Identifier !JoinId !VarId
    | RCUnsupportedLetRec !Identifier
    deriving (Eq, Show)

-- | A boxed variable is available when it is an external borrow or the
-- function owns at least one reference to it.
data RefState = RefState
    { isBorrowed :: !Bool
    , ownedRefs :: !Int
    }

data Use = Borrow !VarId | Consume !VarId

data Env = Env
    { envDecl :: !Identifier
    , envModule :: !CModule
    , envBoxed :: !(Map VarId RefState)
    , envPlain :: !(Map VarId Rep)
    , envJoins :: !(Map JoinId (Map VarId Int, [Bool]))
    }

lintRC :: CModule -> Either [RCLintError] ()
lintRC cmodule = case lintClosedLCNF cmodule of
    Left structural -> Left (map RCStructural structural)
    Right () -> case concatMap checkDeclaration (Map.elems (cmoduleDeclarations cmodule)) of
        [] -> Right ()
        errors -> Left errors
  where
    checkDeclaration declaration =
        verify (entryEnv cmodule declaration) (funBody declaration)

entryEnv :: CModule -> FunDecl -> Env
entryEnv cmodule declaration =
    Env
        { envDecl = funName declaration
        , envModule = cmodule
        , envBoxed = Map.fromList [(paramId param, RefState (paramBorrowed param) (if paramBorrowed param then 0 else 1)) | param <- params, paramRep param == RBoxed]
        , envPlain = Map.fromList [(paramId param, paramRep param) | param <- params, paramRep param /= RBoxed]
        , envJoins = Map.empty
        }
  where
    params = funParams declaration

useAll :: Env -> [Use] -> ([RCLintError], Env)
useAll env uses =
    let consumes = [use | use@(Consume _) <- uses]
        borrows = [use | use@(Borrow _) <- uses]
     in foldl step ([], env) (consumes ++ borrows)
  where
    step (errors, current) use = let (more, next) = useOne current use in (errors ++ more, next)

useOne :: Env -> Use -> ([RCLintError], Env)
useOne env use = case use of
    Borrow v -> case Map.lookup v (envBoxed env) of
        Just state
            | isBorrowed state || ownedRefs state > 0 -> ([], env)
            | otherwise -> ([RCUseAfterConsume (envDecl env) v], env)
        Nothing -> ([], env)
    Consume v -> case Map.lookup v (envBoxed env) of
        Just state
            | ownedRefs state > 0 -> ([], env{envBoxed = Map.insert v state{ownedRefs = ownedRefs state - 1} (envBoxed env)})
            | otherwise -> ([RCConsumeWithoutOwnership (envDecl env) v], env)
        Nothing -> ([], env)

bindBoxed :: [VarId] -> Env -> Env
bindBoxed vars env = env{envBoxed = foldr (\v -> Map.insert v (RefState False 1)) (envBoxed env) vars}

-- | A join parameter is owned unless its metadata (wrongly) says borrowed; a
-- borrowed one is an external borrow so checking can continue.
bindJoinParam :: Param -> Env -> Env
bindJoinParam param env
    | paramRep param == RBoxed = env{envBoxed = Map.insert (paramId param) (RefState (paramBorrowed param) (if paramBorrowed param then 0 else 1)) (envBoxed env)}
    | otherwise = bindParam param env

-- | After an unsupported letrec, binders are merely available.
bindRecovery :: Param -> Env -> Env
bindRecovery param env
    | paramRep param == RBoxed = env{envBoxed = Map.insert (paramId param) (RefState True 0) (envBoxed env)}
    | otherwise = bindParam param env

bindParam :: Param -> Env -> Env
bindParam param env
    | paramRep param == RBoxed = bindBoxed [paramId param] env
    | otherwise = env{envPlain = Map.insert (paramId param) (paramRep param) (envPlain env)}

ownedMap :: Env -> Map VarId Int
ownedMap env = Map.filter (> 0) (Map.map ownedRefs (envBoxed env))

leaks :: Env -> [RCLintError]
leaks env = [RCLeakedReferences (envDecl env) (Map.toAscList owned) | let owned = ownedMap env, not (Map.null owned)]

-- | Whether the target's parameter at an index takes ownership.
ownedAt :: Env -> Identifier -> Int -> Bool
ownedAt env target index = case Map.lookup target (cmoduleDeclarations (envModule env)) of
    Just declaration -> case drop index (funParams declaration) of
        param : _ -> paramRep param == RBoxed && not (paramBorrowed param)
        [] -> False
    Nothing -> False

callUses :: Env -> Identifier -> [Arg] -> [Use]
callUses env target arguments =
    [if ownedAt env target index then Consume v else Borrow v | (index, AVar v) <- zip [0 ..] arguments]

valueUses :: Env -> LetVal -> [Use]
valueUses env value = case value of
    LValArg (AVar v) -> [Consume v]
    LValApp function arguments -> Borrow function : [Consume v | AVar v <- arguments]
    LValDirect target arguments -> callUses env target arguments
    LValPap _ arguments -> [Consume v | AVar v <- arguments]
    LValCtor _ arguments -> [Consume v | AVar v <- arguments]
    LValProj _ source -> [Borrow source]
    LValPrim (LPrimPure ArraySet) arguments -> [if index == 1 then Borrow v else Consume v | (index, AVar v) <- zip [0 :: Int ..] arguments]
    LValPrim _ arguments -> [Borrow v | AVar v <- arguments]
    LValReset source _ -> [Consume source]
    LValReuse token _ arguments -> Consume token : [Consume v | AVar v <- arguments]
    _ -> []

verify :: Env -> Code -> [RCLintError]
verify env code = case code of
    CLet param value rest ->
        let (errors, used) = useAll env (valueUses env value)
         in errors ++ verify (bindParam param used) rest
    CLetRec bindings rest -> RCUnsupportedLetRec (envDecl env) : verify (foldr bindRecovery env (map fst bindings)) rest
    CInc v rest -> case count v of
        Left errors -> errors ++ verify env rest
        Right state
            | isBorrowed state || ownedRefs state > 0 ->
                verify env{envBoxed = Map.insert v state{ownedRefs = ownedRefs state + 1} (envBoxed env)} rest
            | otherwise -> RCUseAfterConsume (envDecl env) v : verify env rest
    CDec v rest -> case count v of
        Left errors -> errors ++ verify env rest
        Right state
            | ownedRefs state > 0 -> verify env{envBoxed = Map.insert v state{ownedRefs = ownedRefs state - 1} (envBoxed env)} rest
            | otherwise -> RCDecrementWithoutOwnership (envDecl env) v : verify env rest
    CJoin join params rhs body ->
        let baseline = ownedMap env
            flags = [paramRep param == RBoxed && not (paramBorrowed param) | param <- params]
            joined = env{envJoins = Map.insert join (baseline, flags) (envJoins env)}
            unsafe = [RCBorrowedJoinParameter (envDecl env) join (paramId param) | param <- params, paramRep param == RBoxed, paramBorrowed param]
         in unsafe ++ verify joined body ++ verify (foldr bindJoinParam joined params) rhs
    CJump join arguments -> case Map.lookup join (envJoins env) of
        Nothing -> []
        Just (baseline, flags) ->
            let uses = [if flag then Consume v else Borrow v | (flag, AVar v) <- zip flags arguments]
                (errors, after) = useAll env uses
                actual = ownedMap after
             in errors ++ [RCJumpBalance (envDecl env) join (Map.toAscList baseline) (Map.toAscList actual) | actual /= baseline]
    CCase scrutinee alternatives ->
        let (errors, _) = useOne env (Borrow scrutinee)
         in errors ++ concatMap (alternative env) alternatives
    CReturn argument ->
        let (errors, after) = useAll env [Consume v | AVar v <- [argument]]
         in errors ++ leaks after
    CTailCall target arguments ->
        let (errors, after) = useAll env (callUses env target arguments)
         in errors ++ leaks after
    CUnreachable -> leaks env
  where
    -- A counting operation needs a boxed variable; its state, or the errors.
    count v = case Map.lookup v (envBoxed env) of
        Just state -> Right state
        Nothing -> Left [RCCountNonBoxed (envDecl env) v (Map.findWithDefault RBoxed v (envPlain env))]

alternative :: Env -> Alt -> [RCLintError]
alternative env alt = case alt of
    AltCtor _ binders body -> verify (bindBoxed binders env) body
    AltLit _ body -> verify env body
    AltDefault body -> verify env body
