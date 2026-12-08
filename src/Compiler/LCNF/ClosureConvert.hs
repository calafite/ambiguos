-- | Closure conversion support: exact lexical free-variable analysis of LCNF.
module Compiler.LCNF.ClosureConvert
    ( ClosureConvertError (..)
    , freeVariablesCode
    ) where

import AST (Identifier)
import Compiler.LCNF
import Compiler.LCNF.Lint (LCNFLintError)
import Data.Set (Set)
import qualified Data.Set as Set

-- | 'ClosureInputInvalid' also reports a module that fails to lint after
-- conversion.
data ClosureConvertError
    = ClosureInputInvalid [LCNFLintError]
    | ClosureNameCollision Identifier
    deriving (Eq, Show)

freeVariablesCode :: Code -> Set VarId
freeVariablesCode code = case code of
    CLet param value rest ->
        freeVariablesValue value `Set.union` Set.delete (paramId param) (freeVariablesCode rest)
    CLetRec bindings rest ->
        let bound = Set.fromList (map (paramId . fst) bindings)
            inner = Set.unions (freeVariablesCode rest : map (freeVariablesValue . snd) bindings)
         in inner `Set.difference` bound
    CJoin _ params rhs body ->
        (freeVariablesCode rhs `Set.difference` Set.fromList (map paramId params)) `Set.union` freeVariablesCode body
    CJump _ arguments -> freeArguments arguments
    CCase scrutinee alternatives ->
        Set.insert scrutinee (Set.unions (map freeAlternative alternatives))
    CReturn argument -> freeArgument argument
    CTailCall _ arguments -> freeArguments arguments
    CUnreachable -> Set.empty
  where
    freeAlternative alternative = case alternative of
        AltCtor _ binders body -> freeVariablesCode body `Set.difference` Set.fromList binders
        AltLit _ body -> freeVariablesCode body
        AltDefault body -> freeVariablesCode body

freeVariablesValue :: LetVal -> Set VarId
freeVariablesValue value = case value of
    LValArg argument -> freeArgument argument
    LValApp function arguments -> Set.insert function (freeArguments arguments)
    LValDirect _ arguments -> freeArguments arguments
    LValPap _ arguments -> freeArguments arguments
    LValClosure params body -> freeVariablesCode body `Set.difference` Set.fromList (map paramId params)
    LValCtor _ arguments -> freeArguments arguments
    LValProj _ source -> Set.singleton source
    LValPrim _ arguments -> freeArguments arguments
    LValReset source -> Set.singleton source
    LValReuse token _ arguments -> Set.insert token (freeArguments arguments)

freeArgument :: Arg -> Set VarId
freeArgument argument = case argument of
    AVar v -> Set.singleton v
    _ -> Set.empty

freeArguments :: [Arg] -> Set VarId
freeArguments = Set.unions . map freeArgument
