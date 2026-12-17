-- | Local constructor reuse. Where a case branch owns its scrutinee, never
-- mentions it again, and builds a constructor that fits in the scrutinee's
-- block before any control flow, the scrutinee is reset into a reuse token and
-- the allocation becomes a reuse of it. Only the first eligible straight-line
-- allocation of each branch is rewritten, and the pass is idempotent.
module Compiler.LCNF.Reuse
    ( reuseConstructors
    , reusableAlternative
    ) where

import Compiler.LCNF
import Compiler.LCNF.ClosureConvert (freeVariablesCode)
import Control.Monad (guard)
import Control.Monad.State.Strict (State, evalState, get, put)
import qualified Data.Map.Strict as Map
import Data.Maybe (isJust)
import Data.Set (Set)
import qualified Data.Set as Set

reuseConstructors :: CModule -> CModule
reuseConstructors cmodule = cmodule{cmoduleDeclarations = Map.map reuseDeclaration (cmoduleDeclarations cmodule)}

reuseDeclaration :: FunDecl -> FunDecl
reuseDeclaration declaration = declaration{funBody = evalState (rewrite owned Set.empty (funBody declaration)) firstFresh}
  where
    params = funParams declaration
    owned = Set.fromList [paramId param | param <- params, paramRep param == RBoxed, not (paramBorrowed param)]
    firstFresh = 1 + maximum (0 : map unVarId (map paramId params ++ binderIds (funBody declaration)))

binderIds :: Code -> [VarId]
binderIds code = case code of
    CLet param value rest -> paramId param : valueIds value ++ binderIds rest
    CLetRec bindings rest -> concat [paramId param : valueIds value | (param, value) <- bindings] ++ binderIds rest
    CJoin _ params rhs body -> map paramId params ++ binderIds rhs ++ binderIds body
    CCase _ alternatives -> concatMap alternativeIds alternatives
    CInc _ rest -> binderIds rest
    CDec _ rest -> binderIds rest
    _ -> []
  where
    valueIds value = case value of
        LValClosure params body -> map paramId params ++ binderIds body
        _ -> []
    alternativeIds alternative = case alternative of
        AltCtor _ binders body -> binders ++ binderIds body
        AltLit _ body -> binderIds body
        AltDefault body -> binderIds body

type Fresh = State Int

rewrite :: Set VarId -> Set VarId -> Code -> Fresh Code
rewrite owned joinPreserved code = case code of
    CLet param value rest -> CLet param value <$> rewrite (own param owned) joinPreserved rest
    CLetRec bindings rest -> CLetRec bindings <$> rewrite owned joinPreserved rest
    CJoin join params rhs body ->
        let preservedForBody = Set.union joinPreserved owned
            preservedForRhs = if jumpsTo join rhs then preservedForBody else joinPreserved
         in CJoin join params <$> rewrite (foldr own owned params) preservedForRhs rhs <*> rewrite owned preservedForBody body
    CCase scrutinee alternatives -> CCase scrutinee <$> mapM (alternative scrutinee) alternatives
    CInc v rest -> CInc v <$> rewrite owned joinPreserved rest
    CDec v rest -> CDec v <$> rewrite owned joinPreserved rest
    _ -> pure code
  where
    own param set = if paramRep param == RBoxed then Set.insert (paramId param) set else set
    jumpsTo target inner = case inner of
        CLet _ value rest -> jumpsToVal target value || jumpsTo target rest
        CLetRec bindings rest -> any (jumpsToVal target . snd) bindings || jumpsTo target rest
        CJoin _ _ rhs body -> jumpsTo target rhs || jumpsTo target body
        CJump join _ -> join == target
        CCase _ alternatives -> any (jumpsTo target . altBody) alternatives
        CInc _ rest -> jumpsTo target rest
        CDec _ rest -> jumpsTo target rest
        _ -> False
    jumpsToVal target value = case value of
        LValClosure _ body -> jumpsTo target body
        _ -> False
    altBody alt = case alt of
        AltCtor _ _ body -> body
        AltLit _ body -> body
        AltDefault body -> body
    alternative scrutinee alt = case alt of
        AltCtor oldTag binders body -> do
            body' <- rewrite (Set.union owned (Set.fromList binders)) joinPreserved body
            if Set.member scrutinee owned && Set.notMember scrutinee joinPreserved && Set.notMember scrutinee (freeVariablesCode body)
                then case inject (ctorArity oldTag) body' of
                    Nothing -> pure (AltCtor oldTag binders body')
                    Just (capacity, build) -> do
                        token <- get
                        put (token + 1)
                        let tokenParam = Param (VarId token) RBoxed False
                        pure (AltCtor oldTag binders (CLet tokenParam (LValReset scrutinee capacity) (build (VarId token))))
                else pure (AltCtor oldTag binders body')
        AltLit literal body -> AltLit literal <$> rewrite owned joinPreserved body
        AltDefault body -> AltDefault <$> rewrite owned joinPreserved body

-- | Whether a branch of a case on the given scrutinee could reuse its block:
-- the scrutinee is dead in the branch and a fitting allocation starts it.
reusableAlternative :: VarId -> Alt -> Bool
reusableAlternative scrutinee alternative = case alternative of
    AltCtor oldTag _ body -> Set.notMember scrutinee (freeVariablesCode body) && isJust (inject (ctorArity oldTag) body)
    _ -> False

-- | The first constructor allocation of the straight-line prefix that fits in
-- a block of the given arity: its capacity and a rebuild given the token.
inject :: Int -> Code -> Maybe (Int, VarId -> Code)
inject capacity code = case code of
    CLet param (LValCtor tag arguments) rest
        | ctorArity tag <= capacity ->
            Just (ctorArity tag, \token -> CLet param (LValReuse token tag arguments) rest)
    CLet _ (LValReuse {}) _ -> Nothing
    CLet param value rest -> fmap (fmap (\build token -> CLet param value (build token))) (inject capacity rest)
    CInc v rest -> fmap (fmap (\build token -> CInc v (build token))) (inject capacity rest)
    CDec v rest -> fmap (fmap (\build token -> CDec v (build token))) (inject capacity rest)
    -- Every alternative is its own path, so each may take the token; a join
    -- may be re-entered, so the search never goes through one.
    CCase scrutinee alternatives -> do
        let injected = map (injectAlternative capacity) alternatives
        guard (any isJust injected)
        let required = maximum [needed | Just (needed, _) <- injected]
            rebuild token alternative result = case result of
                Just (_, build) -> build token
                Nothing -> alternative
        pure (required, \token -> CCase scrutinee (zipWith (rebuild token) alternatives injected))
    _ -> Nothing

injectAlternative :: Int -> Alt -> Maybe (Int, VarId -> Alt)
injectAlternative capacity alternative = case alternative of
    AltCtor tag binders body -> fmap (fmap (AltCtor tag binders .)) (inject capacity body)
    AltLit literal body -> fmap (fmap (AltLit literal .)) (inject capacity body)
    AltDefault body -> fmap (fmap (AltDefault .)) (inject capacity body)
