{-# LANGUAGE OverloadedStrings #-}

-- | First closure-conversion slice: exact free-variable analysis and lifting
-- of local closures into top-level functions plus partial applications.
--
-- Closures that are immediate right-hand sides of a @CLetRec@ are kept in
-- place (recursive groups are a later slice); closures nested inside their
-- bodies are still lifted. The result is therefore not yet closed.
module Compiler.LCNF.ClosureConvert
    ( ClosureConvertError (..)
    , freeVariablesCode
    , liftNonRecursiveClosures
    ) where

import AST (Identifier (..))
import Compiler.LCNF
import Compiler.LCNF.Lint (LCNFLintError, lintLCNF)
import Control.Monad.State.Strict (State, get, put, runState)
import qualified Data.Map.Strict as Map
import Data.Map.Strict (Map)
import Data.Set (Set)
import qualified Data.Set as Set
import qualified Data.Text as Text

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

data LiftState = LiftState
    { liftCounter :: !Int
    , liftGenerated :: !(Map Identifier FunDecl)
    }

type LiftM = State LiftState

liftNonRecursiveClosures :: CModule -> Either ClosureConvertError CModule
liftNonRecursiveClosures cmodule = do
    either (Left . ClosureInputInvalid) Right (lintLCNF cmodule)
    let originals = cmoduleDeclarations cmodule
        (rewritten, final) =
            runState
                (mapM (liftDeclaration originals) (Map.elems originals))
                (LiftState 0 Map.empty)
        generated = liftGenerated final
    case Map.keys (Map.intersection originals generated) of
        collision : _ -> Left (ClosureNameCollision collision)
        [] -> do
            let converted =
                    cmodule
                        { cmoduleDeclarations =
                            Map.union generated (Map.fromList [(funName d, d) | d <- rewritten])
                        }
            either (Left . ClosureInputInvalid) Right (lintLCNF converted)
            pure converted

liftDeclaration :: Map Identifier FunDecl -> FunDecl -> LiftM FunDecl
liftDeclaration originals declaration = do
    body <- liftCode originals (funName declaration) (funBody declaration)
    pure declaration{funBody = body}

liftCode :: Map Identifier FunDecl -> Identifier -> Code -> LiftM Code
liftCode originals enclosing = go
  where
    go code = case code of
        CLet param value rest -> do
            value' <- liftValue originals enclosing value
            CLet param value' <$> go rest
        CLetRec bindings rest -> do
            bindings' <- mapM (\(param, value) -> (,) param <$> liftRecursive value) bindings
            CLetRec bindings' <$> go rest
        CJoin join params rhs body -> do
            rhs' <- go rhs
            CJoin join params rhs' <$> go body
        CCase scrutinee alternatives -> CCase scrutinee <$> mapM liftAlternative alternatives
        _ -> pure code
    -- An immediate letrec closure stays, but its body is still converted.
    liftRecursive value = case value of
        LValClosure params body -> LValClosure params <$> go body
        _ -> liftValue originals enclosing value
    liftAlternative alternative = case alternative of
        AltCtor tag binders body -> AltCtor tag binders <$> go body
        AltLit literal body -> AltLit literal <$> go body
        AltDefault body -> AltDefault <$> go body

liftValue :: Map Identifier FunDecl -> Identifier -> LetVal -> LiftM LetVal
liftValue originals enclosing value = case value of
    LValClosure params body -> do
        body' <- liftCode originals enclosing body
        let captures = Set.toAscList (freeVariablesValue (LValClosure params body'))
        name <- freshName originals enclosing
        let hoisted =
                FunDecl
                    { funName = name
                    , funParams = [Param capture RBoxed False | capture <- captures] ++ params
                    , funRetRep = RBoxed
                    , funBody = body'
                    , funIsGlobal = False
                    , funInline = Small
                    , funDictArity = 0
                    }
        state <- get
        put state{liftGenerated = Map.insert name hoisted (liftGenerated state)}
        pure (LValPap name (map AVar captures))
    _ -> pure value

-- | The next unused @<enclosing>_lam_<n>@; taken names are skipped.
freshName :: Map Identifier FunDecl -> Identifier -> LiftM Identifier
freshName originals enclosing = do
    state <- get
    let isTaken candidate = Map.member candidate originals || Map.member candidate (liftGenerated state)
        search n =
            let candidate = Identifier (unIdentifier enclosing <> "_lam_" <> Text.pack (show n))
             in if isTaken candidate then search (n + 1) else (n, candidate)
        (chosen, name) = search (liftCounter state)
    put state{liftCounter = chosen + 1}
    pure name
