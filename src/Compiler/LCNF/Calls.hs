{-
author: Walter Linhares
created: 2026-12-08
modified: 2026-12-18
-}

{- | call preparation passes over closed LCNF: statically known calls become
direct calls or larger partial applications, exact return-calls become tail
calls, and self tail calls become jumps to a recursive loop join.
-}
module Compiler.LCNF.Calls (
    CallPassError (..),
    rewriteKnownCalls,
    materializeGlobalValues,
    loopifyTailCalls,
    prepareCalls,
) where

import AST (Identifier)
import Compiler.LCNF
import Compiler.LCNF.ClosureConvert (freeVariablesCode)
import Compiler.LCNF.Lint (LCNFLintError, lintClosedLCNF)
import Control.Monad.State.Strict (State, evalState, get, put)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set

newtype CallPassError = CallPassInvalid [LCNFLintError]
    deriving (Eq, Show)

-- slow motion mistake, tumbling i call out your name

{- | what a variable is statically known to hold: a declaration applied to some
captured arguments, or a constructor whose callable fields may be known.
-}
data KnownValue
    = KnownCallee Identifier [Arg]
    | KnownConstructor CtorTag [Maybe KnownValue]

type Known = Map VarId KnownValue

validate :: CModule -> Either CallPassError ()
validate cmodule = either (Left . CallPassInvalid) Right (lintClosedLCNF cmodule)

rewriteKnownCalls :: CModule -> Either CallPassError CModule
rewriteKnownCalls cmodule = do
    validate cmodule
    let rewritten = cmodule{cmoduleDeclarations = Map.map rewriteDeclaration (cmoduleDeclarations cmodule)}
        rewriteDeclaration declaration =
            let firstFresh = 1 + maximum (0 : map unVarId (map paramId (funParams declaration) ++ fst (binderIds (funBody declaration))))
             in declaration{funBody = evalState (rewriteCode cmodule Map.empty (funBody declaration)) firstFresh}
    validate rewritten
    pure rewritten

forget :: [VarId] -> Known -> Known
forget ids known = foldr Map.delete known ids

{- | known calls become direct calls or partial applications. a known call with
more arguments than the declaration takes is split into the saturated direct
call and a dynamic application of its result to the rest.
-}
rewriteCode :: CModule -> Known -> Code -> State Int Code
rewriteCode cmodule = go
  where
    declarations = cmoduleDeclarations cmodule
    go :: Known -> Code -> State Int Code
    go known code = case code of
        CLet param value rest -> case overapplication known value of
            Just (target, saturated, remaining) -> do
                next <- get
                put (next + 1)
                let intermediate = Param (VarId next) RBoxed False
                rest' <- go (Map.delete (paramId param) known) rest
                pure (CLet intermediate (LValDirect target saturated) (CLet param (LValApp (paramId intermediate) remaining) rest'))
            Nothing -> do
                value' <- rewriteValue known value
                let known' = remember param value' (Map.delete (paramId param) known)
                CLet param value' <$> go known' rest
        CLetRec bindings rest -> do
            let inner = forget (map (paramId . fst) bindings) known
            bindings' <- mapM (\(param, value) -> (,) param <$> rewriteValue inner value) bindings
            CLetRec bindings' <$> go inner rest
        CJoin join params rhs body ->
            CJoin join params <$> go (forget (map paramId params) known) rhs <*> go known body
        CCase scrutinee alternatives -> CCase scrutinee <$> mapM (alternative known) alternatives
        CInc v rest -> CInc v <$> go known rest
        CDec v rest -> CDec v <$> go known rest
        _ -> pure code
    alternative :: Known -> Alt -> State Int Alt
    alternative known alt = case alt of
        AltCtor tag binders body -> AltCtor tag binders <$> go (forget binders known) body
        AltLit literal body -> AltLit literal <$> go known body
        AltDefault body -> AltDefault <$> go known body
    overapplication known value = case value of
        LValApp function arguments
            | Just (KnownCallee target captured) <- Map.lookup function known
            , Just declaration <- Map.lookup target declarations
            , let everything = captured ++ arguments
                  arity = length (funParams declaration)
            , length everything > arity ->
                Just (target, take arity everything, drop arity everything)
        _ -> Nothing
    rewriteValue :: Known -> LetVal -> State Int LetVal
    rewriteValue known value = case value of
        LValApp function arguments
            | Just (KnownCallee target captured) <- Map.lookup function known
            , Just declaration <- Map.lookup target declarations ->
                let everything = captured ++ arguments
                    arity = length (funParams declaration)
                 in pure $ case compare (length everything) arity of
                        EQ | arity > 0 -> LValDirect target everything
                        LT -> LValPap target everything
                        _ -> value
        LValClosure params body -> LValClosure params <$> go (forget (map paramId params) known) body
        _ -> pure value
    remember param value known = case value of
        LValArg (AGlobal target) | Map.member target declarations -> Map.insert (paramId param) (KnownCallee target []) known
        LValArg (AVar source) | Just callee <- Map.lookup source known -> Map.insert (paramId param) callee known
        LValPap target captured | Map.member target declarations -> Map.insert (paramId param) (KnownCallee target captured) known
        LValCtor tag arguments -> Map.insert (paramId param) (KnownConstructor tag (map (fieldOf known) arguments)) known
        LValProj index source
            | Just (KnownConstructor _ fields) <- Map.lookup source known
            , index >= 0 && index < length fields
            , Just selected <- fields !! index ->
                Map.insert (paramId param) selected known
        _ -> known
    -- a constructor field is known when it is a known variable or a declaration.
    fieldOf known argument = case argument of
        AVar v -> Map.lookup v known
        AGlobal target | Map.member target declarations -> Just (KnownCallee target [])
        _ -> Nothing

prepareCalls :: CModule -> Either CallPassError CModule
prepareCalls cmodule = rewriteKnownCalls cmodule >>= materializeGlobalValues >>= loopifyTailCalls >>= eliminateDeadAliases

{- | turns every declaration used as a value into a runtime value: a nullary
declaration is evaluated by a direct call and any other one becomes a
partial application with no captures. constructor globals stay as they are.
bindings introduced for nested arguments go immediately before the code that
uses them, in argument order.
-}
materializeGlobalValues :: CModule -> Either CallPassError CModule
materializeGlobalValues cmodule = do
    validate cmodule
    let materialized = cmodule{cmoduleDeclarations = Map.map materializeDeclaration (cmoduleDeclarations cmodule)}
    validate materialized
    pure materialized
  where
    declarations = cmoduleDeclarations cmodule
    materializeDeclaration declaration =
        let body = funBody declaration
            firstFresh = 1 + maximum (0 : map unVarId (map paramId (funParams declaration) ++ fst (binderIds body)))
         in declaration{funBody = evalState (materializeCode body) firstFresh}
    declarationValue target = case Map.lookup target declarations of
        Just declaration -> Just (if null (funParams declaration) then LValDirect target [] else LValPap target [])
        Nothing -> Nothing
    -- replaces declaration globals in an argument list, returning the bindings.
    hoist :: [Arg] -> State Int ([(Param, LetVal)], [Arg])
    hoist arguments = do
        results <- mapM hoistOne arguments
        pure (concatMap fst results, map snd results)
    hoistOne :: Arg -> State Int ([(Param, LetVal)], Arg)
    hoistOne argument = case argument of
        AGlobal target | Just value <- declarationValue target -> do
            next <- get
            put (next + 1)
            let param = Param (VarId next) RBoxed False
            pure ([(param, value)], AVar (VarId next))
        _ -> pure ([], argument)
    wrap bindings code = foldr (\(param, value) inner -> CLet param value inner) code bindings
    materializeCode :: Code -> State Int Code
    materializeCode code = case code of
        CLet param (LValArg (AGlobal target)) rest | Just value <- declarationValue target -> CLet param value <$> materializeCode rest
        CLet param value rest -> do
            (bindings, value') <- materializeValue value
            rest' <- materializeCode rest
            pure (wrap bindings (CLet param value' rest'))
        -- simultaneous bindings cannot take hoisted neighbours, so only direct
        -- global bindings and closure bodies change; closed output has no
        -- other shape.
        CLetRec bindings rest -> do
            bindings' <- mapM (\(param, value) -> (,) param <$> letRecValue value) bindings
            CLetRec bindings' <$> materializeCode rest
        CJoin join params rhs body -> CJoin join params <$> materializeCode rhs <*> materializeCode body
        CJump join arguments -> do
            (bindings, arguments') <- hoist arguments
            pure (wrap bindings (CJump join arguments'))
        CCase scrutinee alternatives -> CCase scrutinee <$> mapM materializeAlternative alternatives
        CReturn argument -> do
            (bindings, arguments') <- hoist [argument]
            pure (wrap bindings (CReturn (case arguments' of a : _ -> a; [] -> argument)))
        CTailCall target arguments -> do
            (bindings, arguments') <- hoist arguments
            pure (wrap bindings (CTailCall target arguments'))
        CInc v rest -> CInc v <$> materializeCode rest
        CDec v rest -> CDec v <$> materializeCode rest
        CUnreachable -> pure CUnreachable
    materializeAlternative alt = case alt of
        AltCtor tag binders body -> AltCtor tag binders <$> materializeCode body
        AltLit literal body -> AltLit literal <$> materializeCode body
        AltDefault body -> AltDefault <$> materializeCode body
    letRecValue value = case value of
        LValArg (AGlobal target) | Just replacement <- declarationValue target -> pure replacement
        LValClosure params body -> LValClosure params <$> materializeCode body
        _ -> pure value
    materializeValue :: LetVal -> State Int ([(Param, LetVal)], LetVal)
    materializeValue value = case value of
        LValApp function arguments -> rebuild arguments (LValApp function)
        LValDirect target arguments -> rebuild arguments (LValDirect target)
        LValPap target arguments -> rebuild arguments (LValPap target)
        LValCtor tag arguments -> rebuild arguments (LValCtor tag)
        LValPrim operation arguments -> rebuild arguments (LValPrim operation)
        LValReuse token tag arguments -> rebuild arguments (LValReuse token tag)
        LValClosure params body -> (,) [] . LValClosure params <$> materializeCode body
        _ -> pure ([], value)
    rebuild :: [Arg] -> ([Arg] -> LetVal) -> State Int ([(Param, LetVal)], LetVal)
    rebuild arguments build = do
        (bindings, arguments') <- hoist arguments
        pure (bindings, build arguments')

{- | drops @let x = arg@ and partial-application bindings whose variable is
never used. every other right-hand side stays.
-}
eliminateDeadAliases :: CModule -> Either CallPassError CModule
eliminateDeadAliases cmodule = do
    validate cmodule
    let cleaned = cmodule{cmoduleDeclarations = Map.map (\declaration -> declaration{funBody = cleanAliases (funBody declaration)}) (cmoduleDeclarations cmodule)}
    validate cleaned
    pure cleaned

-- | aliases and partial applications are pure, so unused ones can go.
isAdministrative :: LetVal -> Bool
isAdministrative value = case value of
    LValArg _ -> True
    LValPap _ _ -> True
    _ -> False

cleanAliases :: Code -> Code
cleanAliases code = case code of
    CLet param value rest
        | isAdministrative value ->
            let rest' = cleanAliases rest
             in if Set.member (paramId param) (freeVariablesCode rest') then CLet param value rest' else rest'
    CLet param value rest -> CLet param (mapValueCode cleanAliases value) (cleanAliases rest)
    CLetRec bindings rest -> CLetRec [(param, mapValueCode cleanAliases value) | (param, value) <- bindings] (cleanAliases rest)
    CJoin join params rhs body -> CJoin join params (cleanAliases rhs) (cleanAliases body)
    CCase scrutinee alternatives -> CCase scrutinee (map (mapAlt cleanAliases) alternatives)
    CInc v rest -> CInc v (cleanAliases rest)
    CDec v rest -> CDec v (cleanAliases rest)
    _ -> code

{- | removes identity joins, turns exact return-calls into tail calls, and
loops every declaration that tail-calls itself.
-}
loopifyTailCalls :: CModule -> Either CallPassError CModule
loopifyTailCalls cmodule = do
    validate cmodule
    let converted = cmodule{cmoduleDeclarations = Map.map prepareDeclaration (cmoduleDeclarations cmodule)}
    validate converted
    pure converted

prepareDeclaration :: FunDecl -> FunDecl
prepareDeclaration declaration =
    let body = tailCalls (eliminateIdentityJoins (funBody declaration))
     in declaration{funBody = if callsItself (funName declaration) body then loopify declaration body else body}

callsItself :: Identifier -> Code -> Bool
callsItself name = any (== name) . tailTargets
  where
    tailTargets code = case code of
        CTailCall target _ -> [target]
        CLet _ value rest -> valueTargets value ++ tailTargets rest
        CLetRec bindings rest -> concatMap (valueTargets . snd) bindings ++ tailTargets rest
        CJoin _ _ rhs body -> tailTargets rhs ++ tailTargets body
        CCase _ alternatives -> concatMap (tailTargets . altBody) alternatives
        CInc _ rest -> tailTargets rest
        CDec _ rest -> tailTargets rest
        _ -> []
    valueTargets value = case value of
        LValClosure _ body -> tailTargets body
        _ -> []

altBody :: Alt -> Code
altBody alternative = case alternative of
    AltCtor _ _ body -> body
    AltLit _ body -> body
    AltDefault body -> body

mapAlt :: (Code -> Code) -> Alt -> Alt
mapAlt f alternative = case alternative of
    AltCtor tag binders body -> AltCtor tag binders (f body)
    AltLit literal body -> AltLit literal (f body)
    AltDefault body -> AltDefault (f body)

mapValueCode :: (Code -> Code) -> LetVal -> LetVal
mapValueCode f value = case value of
    LValClosure params body -> LValClosure params (f body)
    _ -> value

{- | drops @join j(p) = return p@ by returning at each jump. closures are
barriers, so jumps never cross them.
-}
eliminateIdentityJoins :: Code -> Code
eliminateIdentityJoins code = case code of
    CJoin join [param] (CReturn (AVar returned)) body
        | paramId param == returned -> eliminateIdentityJoins (jumpsToReturns join body)
    CJoin join params rhs body -> CJoin join params (eliminateIdentityJoins rhs) (eliminateIdentityJoins body)
    CLet param value rest -> CLet param (mapValueCode eliminateIdentityJoins value) (eliminateIdentityJoins rest)
    CLetRec bindings rest -> CLetRec [(param, mapValueCode eliminateIdentityJoins value) | (param, value) <- bindings] (eliminateIdentityJoins rest)
    CCase scrutinee alternatives -> CCase scrutinee (map (mapAlt eliminateIdentityJoins) alternatives)
    CInc v rest -> CInc v (eliminateIdentityJoins rest)
    CDec v rest -> CDec v (eliminateIdentityJoins rest)
    _ -> code

jumpsToReturns :: JoinId -> Code -> Code
jumpsToReturns target = go
  where
    go code = case code of
        CJump join [argument] | join == target -> CReturn argument
        CJoin join params rhs body -> CJoin join params (go rhs) (go body)
        CLet param value rest -> CLet param value (go rest)
        CLetRec bindings rest -> CLetRec bindings (go rest)
        CCase scrutinee alternatives -> CCase scrutinee (map (mapAlt go) alternatives)
        CInc v rest -> CInc v (go rest)
        CDec v rest -> CDec v (go rest)
        _ -> code

-- | @let r = call f(args) in return r@ is a tail call.
tailCalls :: Code -> Code
tailCalls code = case code of
    CLet result (LValDirect target arguments) (CReturn (AVar returned))
        | paramId result == returned -> CTailCall target arguments
    CLet param value rest -> CLet param (mapValueCode tailCalls value) (tailCalls rest)
    CLetRec bindings rest -> CLetRec [(param, mapValueCode tailCalls value) | (param, value) <- bindings] (tailCalls rest)
    CJoin join params rhs body -> CJoin join params (tailCalls rhs) (tailCalls body)
    CCase scrutinee alternatives -> CCase scrutinee (map (mapAlt tailCalls) alternatives)
    CInc v rest -> CInc v (tailCalls rest)
    CDec v rest -> CDec v (tailCalls rest)
    _ -> code

{- | wraps the body in a recursive join over fresh copies of the parameters and
turns every self tail call into a jump to it.
-}
loopify :: FunDecl -> Code -> Code
loopify declaration body =
    let originalParams = funParams declaration
        (variables, joins) = binderIds body
        highestVar = maximum (0 : map unVarId (map paramId originalParams ++ variables))
        loopJoin = JoinId (maximum (-1 : map unJoinId joins) + 1)
        loopParams = [param{paramId = VarId (highestVar + index)} | (index, param) <- zip [1 ..] originalParams]
        renaming = Map.fromList (zip (map paramId originalParams) (map paramId loopParams))
        looped = selfCallsToJumps (funName declaration) loopJoin (renameCode renaming body)
     in CJoin loopJoin loopParams looped (CJump loopJoin (map (AVar . paramId) originalParams))

binderIds :: Code -> ([VarId], [JoinId])
binderIds code = case code of
    CLet param value rest -> combine ([paramId param], []) (valueIds value) (binderIds rest)
    CLetRec bindings rest -> foldr (\(param, value) acc -> combine ([paramId param], []) (valueIds value) acc) (binderIds rest) bindings
    CJoin join params rhs body -> combine (map paramId params, [join]) (binderIds rhs) (binderIds body)
    CCase _ alternatives -> foldr (combine ([], []) . altIds) ([], []) alternatives
    CInc _ rest -> binderIds rest
    CDec _ rest -> binderIds rest
    _ -> ([], [])
  where
    combine (a, b) (c, d) (e, f) = (a ++ c ++ e, b ++ d ++ f)
    valueIds value = case value of
        LValClosure params body -> let (vars, joins) = binderIds body in (map paramId params ++ vars, joins)
        _ -> ([], [])
    altIds alternative = case alternative of
        AltCtor _ binders body -> let (vars, joins) = binderIds body in (binders ++ vars, joins)
        AltLit _ body -> binderIds body
        AltDefault body -> binderIds body

selfCallsToJumps :: Identifier -> JoinId -> Code -> Code
selfCallsToJumps name loopJoin = go
  where
    go code = case code of
        CTailCall target arguments | target == name -> CJump loopJoin arguments
        CLet param value rest -> CLet param (mapValueCode go value) (go rest)
        CLetRec bindings rest -> CLetRec [(param, mapValueCode go value) | (param, value) <- bindings] (go rest)
        CJoin join params rhs body -> CJoin join params (go rhs) (go body)
        CCase scrutinee alternatives -> CCase scrutinee (map (mapAlt go) alternatives)
        CInc v rest -> CInc v (go rest)
        CDec v rest -> CDec v (go rest)
        _ -> code

{- | replaces uses of the given variables; binders are untouched because SSA
identifiers are unique within a declaration.
-}
renameCode :: Map VarId VarId -> Code -> Code
renameCode renaming = go
  where
    var v = Map.findWithDefault v v renaming
    arg argument = case argument of
        AVar v -> AVar (var v)
        _ -> argument
    value v = case v of
        LValArg a -> LValArg (arg a)
        LValApp function arguments -> LValApp (var function) (map arg arguments)
        LValDirect target arguments -> LValDirect target (map arg arguments)
        LValPap target arguments -> LValPap target (map arg arguments)
        LValClosure params body -> LValClosure params (go body)
        LValCtor tag arguments -> LValCtor tag (map arg arguments)
        LValProj index source -> LValProj index (var source)
        LValPrim operation arguments -> LValPrim operation (map arg arguments)
        LValReset source capacity -> LValReset (var source) capacity
        LValReuse token tag arguments -> LValReuse (var token) tag (map arg arguments)
    go code = case code of
        CLet param v rest -> CLet param (value v) (go rest)
        CLetRec bindings rest -> CLetRec [(param, value v) | (param, v) <- bindings] (go rest)
        CJoin join params rhs body -> CJoin join params (go rhs) (go body)
        CJump join arguments -> CJump join (map arg arguments)
        CCase scrutinee alternatives -> CCase (var scrutinee) (map (mapAlt go) alternatives)
        CInc v rest -> CInc (var v) (go rest)
        CDec v rest -> CDec (var v) (go rest)
        CReturn argument -> CReturn (arg argument)
        CTailCall target arguments -> CTailCall target (map arg arguments)
        CUnreachable -> CUnreachable
