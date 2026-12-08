-- | Whole-module elimination of function parameters that are never used.
-- Only declarations that are called exactly (never captured by a partial
-- application or named as a value) lose parameters, so every call site can be
-- rewritten. Removing an argument can make a caller's parameter dead, so the
-- pass runs simultaneous rounds until nothing changes.
module Compiler.LCNF.DeadArgs
    ( DeadArgumentError (..)
    , DeadArgumentStats (..)
    , eliminateDeadArguments
    ) where

import AST (Identifier)
import Compiler.LCNF
import Compiler.LCNF.ClosureConvert (freeVariablesCode)
import Compiler.LCNF.Lint (LCNFLintError, lintClosedLCNF)
import Control.Monad.State.Strict (State, modify', runState)
import qualified Data.Map.Strict as Map
import Data.Map.Strict (Map)
import Data.Set (Set)
import qualified Data.Set as Set

newtype DeadArgumentError = DeadArgumentsInvalid [LCNFLintError]
    deriving (Eq, Show)

-- | Parameters removed, direct and tail call nodes whose argument list shrank,
-- and rounds that removed at least one parameter.
data DeadArgumentStats = DeadArgumentStats
    { removedArguments :: !Int
    , rewrittenCallSites :: !Int
    , eliminationRounds :: !Int
    }
    deriving (Eq, Show)

eliminateDeadArguments :: CModule -> Either DeadArgumentError (CModule, DeadArgumentStats)
eliminateDeadArguments cmodule = do
    either (Left . DeadArgumentsInvalid) Right (lintClosedLCNF cmodule)
    let (result, stats) = rounds cmodule (DeadArgumentStats 0 0 0)
    either (Left . DeadArgumentsInvalid) Right (lintClosedLCNF result)
    pure (result, stats)

rounds :: CModule -> DeadArgumentStats -> (CModule, DeadArgumentStats)
rounds cmodule stats
    | Map.null drops = (cmodule, stats)
    | otherwise = rounds next stats'
  where
    escaping = Set.unions (map (escapes . funBody) (Map.elems (cmoduleDeclarations cmodule)))
    drops =
        Map.fromList
            [ (funName declaration, kept)
            | declaration <- Map.elems (cmoduleDeclarations cmodule)
            , Set.notMember (funName declaration) escaping
            , let used = freeVariablesCode (funBody declaration)
                  kept = [index | (index, param) <- zip [0 ..] (funParams declaration), Set.member (paramId param) used]
            , length kept < length (funParams declaration)
            ]
    (declarations, rewritten) = runState (mapM (rewriteDeclaration drops) (cmoduleDeclarations cmodule)) 0
    next = cmodule{cmoduleDeclarations = declarations}
    removed = sum [length (funParams declaration) - length kept | (name, kept) <- Map.toList drops, Just declaration <- [Map.lookup name (cmoduleDeclarations cmodule)]]
    stats' = DeadArgumentStats (removedArguments stats + removed) (rewrittenCallSites stats + rewritten) (eliminationRounds stats + 1)

rewriteDeclaration :: Map Identifier [Int] -> FunDecl -> State Int FunDecl
rewriteDeclaration drops declaration = do
    body <- rewriteCode drops (funBody declaration)
    pure $ case Map.lookup (funName declaration) drops of
        Nothing -> declaration{funBody = body}
        Just kept ->
            declaration
                { funParams = pick kept (funParams declaration)
                , funBody = body
                , funDictArity = length (filter (< funDictArity declaration) kept)
                }

pick :: [Int] -> [a] -> [a]
pick kept items = [items !! index | index <- kept]

-- | Declarations named as values: by a global or by a partial application.
escapes :: Code -> Set Identifier
escapes code = case code of
    CLet _ value rest -> Set.union (valueEscapes value) (escapes rest)
    CLetRec bindings rest -> Set.unions (escapes rest : map (valueEscapes . snd) bindings)
    CJoin _ _ rhs body -> Set.union (escapes rhs) (escapes body)
    CJump _ arguments -> globals arguments
    CCase _ alternatives -> Set.unions (map (escapes . altBody) alternatives)
    CInc _ rest -> escapes rest
    CDec _ rest -> escapes rest
    CReturn argument -> globals [argument]
    CTailCall _ arguments -> globals arguments
    CUnreachable -> Set.empty
  where
    valueEscapes value = case value of
        LValArg argument -> globals [argument]
        LValApp _ arguments -> globals arguments
        LValDirect _ arguments -> globals arguments
        LValPap target arguments -> Set.insert target (globals arguments)
        LValClosure _ body -> escapes body
        LValCtor _ arguments -> globals arguments
        LValPrim _ arguments -> globals arguments
        LValReuse _ _ arguments -> globals arguments
        LValProj _ _ -> Set.empty
        LValReset _ _ -> Set.empty
    globals arguments = Set.fromList [name | AGlobal name <- arguments]

altBody :: Alt -> Code
altBody alternative = case alternative of
    AltCtor _ _ body -> body
    AltLit _ body -> body
    AltDefault body -> body

-- | Rewrites exact calls, counting the ones whose arguments change.
rewriteCode :: Map Identifier [Int] -> Code -> State Int Code
rewriteCode drops = go
  where
    go code = case code of
        CLet param value rest -> CLet param <$> rewriteValue value <*> go rest
        CLetRec bindings rest -> CLetRec <$> mapM (\(param, value) -> (,) param <$> rewriteValue value) bindings <*> go rest
        CJoin join params rhs body -> CJoin join params <$> go rhs <*> go body
        CCase scrutinee alternatives -> CCase scrutinee <$> mapM alternative alternatives
        CInc v rest -> CInc v <$> go rest
        CDec v rest -> CDec v <$> go rest
        CTailCall target arguments -> CTailCall target <$> filtered target arguments
        _ -> pure code
    alternative alt = case alt of
        AltCtor tag binders body -> AltCtor tag binders <$> go body
        AltLit literal body -> AltLit literal <$> go body
        AltDefault body -> AltDefault <$> go body
    rewriteValue value = case value of
        LValDirect target arguments -> LValDirect target <$> filtered target arguments
        LValClosure params body -> LValClosure params <$> go body
        _ -> pure value
    filtered target arguments = case Map.lookup target drops of
        Just kept | length kept < length arguments -> do
            modify' (+ 1)
            pure (pick kept arguments)
        _ -> pure arguments
