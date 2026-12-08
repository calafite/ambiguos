-- | Lowering from 'Compiler.LIR' into A-normal-form 'Compiler.LCNF'.
--
-- Subexpressions are evaluated left to right in continuation-passing style.
-- Every non-atomic value is bound to a fresh SSA variable, a whole application
-- spine becomes one call, and every case gets a result join so its
-- continuation is emitted once. Binder and join counters are per declaration.
--
-- Limitation: LIR has no datatype grouping, so 'ctorIsEnum' is always 'False';
-- enum-ness cannot be derived soundly here.
module Compiler.LCNF.Lower
    ( LowerError (..)
    , lowerLIR
    ) where

import AST (Identifier)
import Compiler.LCNF
import Compiler.LCNF.Lint (LCNFLintError, lintLCNF)
import Compiler.LIR
    ( LAlt (..)
    , LConTag (..)
    , LDecl (..)
    , LExpr (..)
    , LModule (..)
    , LVar
    )
import Compiler.LIR.Lint (LintError, lintModule)
import Control.Monad.State.Strict (StateT, evalStateT, get, lift, put)
import qualified Data.Map.Strict as Map
import Data.Map.Strict (Map)

data LowerError
    = LowerInvalidLIR ![LintError]
    | LowerUnboundLocal !Identifier !LVar
    | LowerUnsupportedRecursiveRhs !Identifier !LVar !LExpr
    | LowerInvalidLCNF ![LCNFLintError]
    deriving (Eq, Show)

data Counters = Counters
    { nextVar :: !Int
    , nextJoin :: !Int
    }

type LowerM = StateT Counters (Either LowerError)

type Env = Map LVar VarId

lowerLIR :: LModule -> Either LowerError CModule
lowerLIR lmodule = do
    either (Left . LowerInvalidLIR) Right (lintModule lmodule)
    declarations <- mapM lowerDeclaration (Map.elems (lmoduleDeclarations lmodule))
    let cmodule =
            CModule
                { cmoduleConstructors = Map.map convertTag (lmoduleConstructors lmodule)
                , cmoduleDeclarations = Map.fromList [(funName declaration, declaration) | declaration <- declarations]
                }
    either (Left . LowerInvalidLCNF) Right (lintLCNF cmodule)
    pure cmodule

convertTag :: LConTag -> CtorTag
convertTag tag = CtorTag (conTagIndex tag) (conName tag) (conArity tag) False

lowerDeclaration :: LDecl -> Either LowerError FunDecl
lowerDeclaration declaration = flip evalStateT (Counters 0 0) $ do
    let (parameters, body) = peelLambdas (ldeclBody declaration)
    ids <- mapM (const freshVar) parameters
    let env = Map.fromList (zip parameters ids)
    code <- lowerExpr name env body (pure . CReturn)
    pure
        FunDecl
            { funName = name
            , funParams = map boxed ids
            , funRetRep = RBoxed
            , funBody = code
            , funIsGlobal = null parameters
            , funInline = Small
            , funDictArity = ldeclDictArity declaration
            }
  where
    name = ldeclName declaration

boxed :: VarId -> Param
boxed v = Param v RBoxed False

peelLambdas :: LExpr -> ([LVar], LExpr)
peelLambdas expression = case expression of
    LLam v body -> let (more, inner) = peelLambdas body in (v : more, inner)
    _ -> ([], expression)

freshVar :: LowerM VarId
freshVar = do
    counters <- get
    put counters{nextVar = nextVar counters + 1}
    pure (VarId (nextVar counters))

freshJoin :: LowerM JoinId
freshJoin = do
    counters <- get
    put counters{nextJoin = nextJoin counters + 1}
    pure (JoinId (nextJoin counters))

failWith :: LowerError -> LowerM a
failWith = lift . Left

-- | Bind a computed value to a fresh variable and continue with it.
bind :: LetVal -> (Arg -> LowerM Code) -> LowerM Code
bind value continue = do
    v <- freshVar
    rest <- continue (AVar v)
    pure (CLet (boxed v) value rest)

-- | Calls and projections need a variable; alias any other atom.
ensureVar :: Arg -> (VarId -> LowerM Code) -> LowerM Code
ensureVar argument continue = case argument of
    AVar v -> continue v
    _ -> do
        v <- freshVar
        rest <- continue v
        pure (CLet (boxed v) (LValArg argument) rest)

lowerArguments :: Identifier -> Env -> [LExpr] -> ([Arg] -> LowerM Code) -> LowerM Code
lowerArguments name env expressions continue = case expressions of
    [] -> continue []
    expression : rest ->
        lowerExpr name env expression $ \argument ->
            lowerArguments name env rest $ \arguments -> continue (argument : arguments)

lowerExpr :: Identifier -> Env -> LExpr -> (Arg -> LowerM Code) -> LowerM Code
lowerExpr name env expression continue = case expression of
    LVarRef v -> case Map.lookup v env of
        Just mapped -> continue (AVar mapped)
        Nothing -> failWith (LowerUnboundLocal name v)
    LGlobal target -> continue (AGlobal target)
    LLit literal -> continue (ALit literal)
    LUnitErased -> continue AErased
    LUnreachable -> pure CUnreachable
    LCon tag arguments ->
        lowerArguments name env arguments $ \as -> bind (LValCtor (convertTag tag) as) continue
    LPrim operation arguments ->
        lowerArguments name env arguments $ \as -> bind (LValPrim operation as) continue
    LLam _ _ -> do
        closure <- lowerClosure name env expression
        bind closure continue
    LApp _ _ ->
        let (function, arguments) = applicationSpine expression []
         in lowerExpr name env function $ \functionArg ->
                lowerArguments name env arguments $ \as ->
                    ensureVar functionArg $ \functionVar -> bind (LValApp functionVar as) continue
    LLet source value body ->
        lowerExpr name env value $ \valueArg -> do
            v <- freshVar
            rest <- lowerExpr name (Map.insert source v env) body continue
            pure (CLet (boxed v) (LValArg valueArg) rest)
    LLetRec bindings body -> do
        ids <- mapM (const freshVar) bindings
        let env' = foldr (\((source, _), v) acc -> Map.insert source v acc) env (zip bindings ids)
        values <- mapM (recursiveValue env') bindings
        rest <- lowerExpr name env' body continue
        pure (CLetRec [(boxed v, value) | (v, value) <- zip ids values] rest)
    LCase scrutinee alternatives -> do
        join <- freshJoin
        result <- freshVar
        joinBody <- continue (AVar result)
        lowerExpr name env scrutinee $ \scrutineeArg ->
            ensureVar scrutineeArg $ \scrutineeVar -> do
                lowered <- mapM (lowerAlternative name env join) alternatives
                pure (CJoin join [boxed result] joinBody (CCase scrutineeVar lowered))
  where
    recursiveValue env' (source, rhs) = case rhs of
        LLam _ _ -> lowerClosure name env' rhs
        LGlobal target -> pure (LValArg (AGlobal target))
        _ -> failWith (LowerUnsupportedRecursiveRhs name source rhs)

applicationSpine :: LExpr -> [LExpr] -> (LExpr, [LExpr])
applicationSpine expression arguments = case expression of
    LApp function argument -> applicationSpine function (argument : arguments)
    _ -> (expression, arguments)

-- | A lambda chain becomes one closure over all its parameters.
lowerClosure :: Identifier -> Env -> LExpr -> LowerM LetVal
lowerClosure name env expression = do
    let (parameters, body) = peelLambdas expression
    ids <- mapM (const freshVar) parameters
    code <- lowerExpr name (foldr (uncurry Map.insert) env (zip parameters ids)) body (pure . CReturn)
    pure (LValClosure (map boxed ids) code)

lowerAlternative :: Identifier -> Env -> JoinId -> LAlt -> LowerM Alt
lowerAlternative name env join alternative = case alternative of
    LAltCon tag binders body -> do
        ids <- mapM (const freshVar) binders
        code <- lowerExpr name (foldr (uncurry Map.insert) env (zip binders ids)) body jump
        pure (AltCtor (convertTag tag) ids code)
    LAltLit literal body -> AltLit literal <$> lowerExpr name env body jump
    LAltDefault body -> AltDefault <$> lowerExpr name env body jump
  where
    jump argument = pure (CJump join [argument])
