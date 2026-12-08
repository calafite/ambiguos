-- | Borrow inference: decides, for every function parameter and join
-- parameter of a closed, call-prepared module, whether the callee needs to own
-- its argument. A parameter is owned exactly when some path consumes it (or
-- anything aliasing it) by returning it, storing it, passing it to an unknown
-- callee, or passing it to a parameter that is itself owned. Everything else
-- stays borrowed. The result is the least fixed point over the whole module.
module Compiler.LCNF.Ownership
    ( inferBorrowing
    ) where

import AST (Identifier)
import Compiler.LCNF
import Compiler.LCNF.Lint (LCNFLintError, lintClosedLCNF)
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
        CCase _ alternatives -> Set.unions (map (alternative aliases) alternatives)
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
        LValReset source -> (variableOwners aliases source, Set.empty)
        LValClosure params body ->
            (go (foldr (\param acc -> Map.insert (paramId param) Set.empty acc) aliases params) body, Set.empty)
        LValProj _ _ -> (Set.empty, Set.empty)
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
