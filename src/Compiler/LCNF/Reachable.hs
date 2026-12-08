-- | Keeps only the declarations reachable from the given roots. Constructors
-- are never edges; every constructor tag is preserved.
module Compiler.LCNF.Reachable
    ( ReachabilityError (..)
    , retainReachable
    ) where

import AST (Identifier)
import Compiler.LCNF
import qualified Data.Map.Strict as Map
import Data.Set (Set)
import qualified Data.Set as Set

newtype ReachabilityError = ReachabilityUnknownRoot Identifier
    deriving (Eq, Show)

retainReachable :: [Identifier] -> CModule -> Either ReachabilityError CModule
retainReachable roots cmodule = do
    case [root | root <- roots, Map.notMember root declarations] of
        unknown : _ -> Left (ReachabilityUnknownRoot unknown)
        [] -> Right ()
    let reachable = visit Set.empty roots
    pure cmodule{cmoduleDeclarations = Map.filterWithKey (\name _ -> Set.member name reachable) declarations}
  where
    declarations = cmoduleDeclarations cmodule
    visit seen [] = seen
    visit seen (name : rest)
        | Set.member name seen = visit seen rest
        | otherwise = case Map.lookup name declarations of
            Nothing -> visit seen rest
            Just declaration ->
                visit (Set.insert name seen) (Set.toAscList (references declarations (funBody declaration)) ++ rest)

references :: Map.Map Identifier FunDecl -> Code -> Set Identifier
references declarations = code
  where
    named name = if Map.member name declarations then Set.singleton name else Set.empty
    arg argument = case argument of
        AGlobal name -> named name
        _ -> Set.empty
    args = Set.unions . map arg
    code c = case c of
        CLet _ value rest -> Set.union (valueRefs value) (code rest)
        CLetRec bindings rest -> Set.unions (code rest : map (valueRefs . snd) bindings)
        CJoin _ _ rhs body -> Set.union (code rhs) (code body)
        CJump _ arguments -> args arguments
        CCase _ alternatives -> Set.unions (map alternative alternatives)
        CInc _ rest -> code rest
        CDec _ rest -> code rest
        CReturn argument -> arg argument
        CTailCall target arguments -> Set.union (named target) (args arguments)
        CUnreachable -> Set.empty
    valueRefs value = case value of
        LValArg argument -> arg argument
        LValApp _ arguments -> args arguments
        LValDirect target arguments -> Set.union (named target) (args arguments)
        LValPap target arguments -> Set.union (named target) (args arguments)
        LValClosure _ body -> code body
        LValCtor _ arguments -> args arguments
        LValProj _ _ -> Set.empty
        LValPrim _ arguments -> args arguments
        LValReset _ _ -> Set.empty
        LValReuse _ _ arguments -> args arguments
    alternative alt = case alt of
        AltCtor _ _ body -> code body
        AltLit _ body -> code body
        AltDefault body -> code body
