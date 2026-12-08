-- | Call preparation passes over closed LCNF: statically known calls become
-- direct calls or larger partial applications.
module Compiler.LCNF.Calls
    ( CallPassError (..)
    , rewriteKnownCalls
    ) where

import AST (Identifier)
import Compiler.LCNF
import Compiler.LCNF.Lint (LCNFLintError, lintClosedLCNF)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map

newtype CallPassError = CallPassInvalid [LCNFLintError]
    deriving (Eq, Show)

-- | A variable known to hold a declaration applied to some captured arguments.
data KnownCallee = KnownCallee Identifier [Arg]

type Known = Map VarId KnownCallee

validate :: CModule -> Either CallPassError ()
validate cmodule = either (Left . CallPassInvalid) Right (lintClosedLCNF cmodule)

rewriteKnownCalls :: CModule -> Either CallPassError CModule
rewriteKnownCalls cmodule = do
    validate cmodule
    let rewritten =
            cmodule
                { cmoduleDeclarations =
                    Map.map (\declaration -> declaration{funBody = rewriteCode cmodule Map.empty (funBody declaration)}) (cmoduleDeclarations cmodule)
                }
    validate rewritten
    pure rewritten

forget :: [VarId] -> Known -> Known
forget ids known = foldr Map.delete known ids

rewriteCode :: CModule -> Known -> Code -> Code
rewriteCode cmodule = go
  where
    declarations = cmoduleDeclarations cmodule
    go known code = case code of
        CLet param value rest ->
            let value' = rewriteValue known value
                known' = remember param value' (Map.delete (paramId param) known)
             in CLet param value' (go known' rest)
        CLetRec bindings rest ->
            let inner = forget (map (paramId . fst) bindings) known
             in CLetRec [(param, rewriteValue inner value) | (param, value) <- bindings] (go inner rest)
        CJoin join params rhs body ->
            CJoin join params (go (forget (map paramId params) known) rhs) (go known body)
        CCase scrutinee alternatives -> CCase scrutinee (map (alternative known) alternatives)
        _ -> code
    alternative known alt = case alt of
        AltCtor tag binders body -> AltCtor tag binders (go (forget binders known) body)
        AltLit literal body -> AltLit literal (go known body)
        AltDefault body -> AltDefault (go known body)
    rewriteValue known value = case value of
        LValApp function arguments
            | Just (KnownCallee target captured) <- Map.lookup function known
            , Just declaration <- Map.lookup target declarations ->
                let everything = captured ++ arguments
                    arity = length (funParams declaration)
                 in case compare (length everything) arity of
                        EQ | arity > 0 -> LValDirect target everything
                        LT -> LValPap target everything
                        _ -> value
        LValClosure params body -> LValClosure params (go (forget (map paramId params) known) body)
        _ -> value
    remember param value known = case value of
        LValArg (AGlobal target) | Map.member target declarations -> Map.insert (paramId param) (KnownCallee target []) known
        LValArg (AVar source) | Just callee <- Map.lookup source known -> Map.insert (paramId param) callee known
        LValPap target captured | Map.member target declarations -> Map.insert (paramId param) (KnownCallee target captured) known
        _ -> known
