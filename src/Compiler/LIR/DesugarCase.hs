-- author: Walter Linhares
-- created: 2026-12-07
-- modified: 2026-12-25

-- | normalization of source cases into the flat shape the eraser lowers
-- directly. the matrix compiler is shared with function clauses, so nested
-- patterns, guards and fallthrough follow the same semantics.
module Compiler.LIR.DesugarCase
    ( caseNeedsDesugaring
    , desugarCaseBranches
    ) where

import AST (CaseBranch (..), Expression, GuardedRhs (..), Identifier, Literal (..), Pattern (..))
import PatternMatch (KnownTrue, compileCaseBranches)

-- | true when a branch has several or guarded right-hand sides or a pattern
-- that is not a flat constructor, literal, variable or wildcard. where blocks
-- are not handled here.
caseNeedsDesugaring :: [CaseBranch] -> Bool
caseNeedsDesugaring = any needsDesugaring
  where
    needsDesugaring branch = case branchRhss branch of
        [GuardedRhs [] _] -> not (flatPattern (branchPattern branch))
        _ -> True
    flatPattern pattern = case pattern of
        PatCon _ children -> all flatChild children
        PatLit (LitString _) -> False
        PatLit _ -> True
        PatVar _ -> True
        PatWild -> True
        _ -> False
    flatChild child = case child of
        PatVar _ -> True
        PatHidden _ -> True
        PatWild -> True
        _ -> False

-- | rewrite the branches as nested flat cases on the given scrutinee name.
desugarCaseBranches :: KnownTrue -> Identifier -> [CaseBranch] -> Expression
desugarCaseBranches = compileCaseBranches
