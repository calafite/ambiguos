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
    , closureConvert
    ) where

import AST (Identifier (..))
import Compiler.LCNF
import Compiler.LCNF.Lint (LCNFLintError, lintClosedLCNF, lintLCNF)
import Control.Monad.State.Strict (StateT, get, lift, put, runStateT)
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
    | ClosureUnsupportedRecursiveGroup Identifier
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
    CInc v rest -> Set.insert v (freeVariablesCode rest)
    CDec v rest -> Set.insert v (freeVariablesCode rest)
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
    LValReset source _ -> Set.singleton source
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

type LiftM = StateT LiftState (Either ClosureConvertError)

-- | Lifts every closure except immediate recursive-group members, which stay
-- in place.
liftNonRecursiveClosures :: CModule -> Either ClosureConvertError CModule
liftNonRecursiveClosures = convertModule False

-- | Lifts every closure, including recursive groups, to top-level functions.
-- A group's members share one capture list; each lifted body starts by
-- rebuilding a partial application for every member, so self, mutual and
-- first-class uses keep working without cyclic environments.
closureConvert :: CModule -> Either ClosureConvertError CModule
closureConvert cmodule = do
    converted <- convertModule True cmodule
    either (Left . ClosureInputInvalid) Right (lintClosedLCNF converted)
    pure converted

convertModule :: Bool -> CModule -> Either ClosureConvertError CModule
convertModule recursive cmodule = do
    either (Left . ClosureInputInvalid) Right (lintLCNF cmodule)
    let originals = cmoduleDeclarations cmodule
    (rewritten, final) <-
        runStateT
            (mapM (liftDeclaration recursive originals) (Map.elems originals))
            (LiftState 0 Map.empty)
    let generated = liftGenerated final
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

liftDeclaration :: Bool -> Map Identifier FunDecl -> FunDecl -> LiftM FunDecl
liftDeclaration recursive originals declaration = do
    body <- liftCode recursive originals (funName declaration) (funBody declaration)
    pure declaration{funBody = body}

liftCode :: Bool -> Map Identifier FunDecl -> Identifier -> Code -> LiftM Code
liftCode recursive originals enclosing = go
  where
    go code = case code of
        CLet param value rest -> do
            value' <- liftValue recursive originals enclosing value
            CLet param value' <$> go rest
        CLetRec bindings rest
            | recursive -> liftGroup bindings rest
            | otherwise -> do
                bindings' <- mapM (\(param, value) -> (,) param <$> liftRecursive value) bindings
                CLetRec bindings' <$> go rest
        CJoin join params rhs body -> do
            rhs' <- go rhs
            CJoin join params rhs' <$> go body
        CCase scrutinee alternatives -> CCase scrutinee <$> mapM liftAlternative alternatives
        CInc v rest -> CInc v <$> go rest
        CDec v rest -> CDec v <$> go rest
        _ -> pure code
    -- An immediate letrec closure stays, but its body is still converted.
    liftRecursive value = case value of
        LValClosure params body -> LValClosure params <$> go body
        _ -> liftValue recursive originals enclosing value
    -- Names first, then nested closures, one shared capture list, and a
    -- prefix that rebuilds every member inside every lifted body.
    liftGroup bindings rest = do
        names <- mapM (\(_, value) -> memberName value) bindings
        bodies <- mapM (\(_, value) -> memberBody value) bindings
        let groupIds = Set.fromList (map (paramId . fst) bindings)
            captures =
                Set.toAscList
                    ( Set.unions
                        [freeVariablesCode body `Set.difference` Set.fromList (map paramId params) | Just (params, body) <- bodies]
                        `Set.difference` groupIds
                    )
            captureArgs = map AVar captures
            memberValue (name, (_, value)) = case (name, value) of
                (Just lifted, LValClosure _ _) -> LValPap lifted captureArgs
                _ -> value
            members = [(param, memberValue (name, (param, value))) | (name, (param, value)) <- zip names bindings]
            prefix body = foldr (\(param, value) inner -> CLet param value inner) body members
        mapM_ (register captures prefix) (zip names bodies)
        foldr (\(param, value) inner -> CLet param value <$> inner) (go rest) members
    memberName value = case value of
        LValClosure _ _ -> Just <$> freshName originals enclosing
        LValArg (AGlobal _) -> pure Nothing
        _ -> lift (Left (ClosureUnsupportedRecursiveGroup enclosing))
    memberBody value = case value of
        LValClosure params body -> do
            body' <- go body
            pure (Just (params, body'))
        _ -> pure Nothing
    register :: [VarId] -> (Code -> Code) -> (Maybe Identifier, Maybe ([Param], Code)) -> LiftM ()
    register captures prefix (Just name, Just (params, body)) = do
        state <- get
        put
            state
                { liftGenerated =
                    Map.insert
                        name
                        FunDecl
                            { funName = name
                            , funParams = [Param capture RBoxed False | capture <- captures] ++ params
                            , funRetRep = RBoxed
                            , funBody = prefix body
                            , funIsGlobal = False
                            , funInline = Small
                            , funDictArity = 0
                            }
                        (liftGenerated state)
                }
    register _ _ _ = pure ()
    liftAlternative alternative = case alternative of
        AltCtor tag binders body -> AltCtor tag binders <$> go body
        AltLit literal body -> AltLit literal <$> go body
        AltDefault body -> AltDefault <$> go body

liftValue :: Bool -> Map Identifier FunDecl -> Identifier -> LetVal -> LiftM LetVal
liftValue recursive originals enclosing value = case value of
    LValClosure params body -> do
        body' <- liftCode recursive originals enclosing body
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
