-- | Bounded dictionary specialization. A call to a function whose leading
-- runtime parameters are dictionaries, made with dictionary arguments that are
-- pure recipes (calls of nullary or already specialized instance builders, and
-- constructors and partial applications of recipes), is redirected to a clone
-- of the callee with those parameters bound to the rebuilt recipes. Evidence
-- bindings that the rewrite leaves dead are removed. Later inlining and
-- simplification resolve the selected methods.
module Compiler.LCNF.Specialize
    ( SpecializeError (..)
    , SpecializeStats (..)
    , specializeDictionaries
    ) where

import AST (Identifier (..))
import Compiler.LCNF
import Compiler.LCNF.ClosureConvert (freeVariablesCode)
import Compiler.LCNF.Lint (LCNFLintError, lintClosedLCNF)
import Compiler.LCNF.Simplify (isTotalNonTrapping)
import Compiler.LIR (LPrimOp (..))
import Control.Monad (forM)
import Control.Monad.State.Strict (State, get, gets, modify', put, runState)
import Data.Graph (SCC (..), stronglyConnComp)
import qualified Data.Map.Strict as Map
import Data.Map.Strict (Map)
import Data.Maybe (fromMaybe)
import Data.Set (Set)
import qualified Data.Set as Set
import qualified Data.Text as Text

data SpecializeError
    = SpecializeInvalid ![LCNFLintError]
    | SpecializeInvalidOutput ![LCNFLintError]
    deriving (Eq, Show)

data SpecializeStats = SpecializeStats
    { createdDictionarySpecializations :: !Int
    , rewrittenDictionaryCalls :: !Int
    , removedDictionaryBindings :: !Int
    , skippedDictionarySpecializations :: !Int
    }
    deriving (Eq, Show)

instance Semigroup SpecializeStats where
    SpecializeStats a b c d <> SpecializeStats a' b' c' d' = SpecializeStats (a + a') (b + b') (c + c') (d + d')

instance Monoid SpecializeStats where
    mempty = SpecializeStats 0 0 0 0

maxShapeDepth, maxClonesPerTarget, maxClonesTotal :: Int
maxShapeDepth = 4
maxClonesPerTarget = 16
maxClonesTotal = 128

-- | A pure recipe for a dictionary value.
data DictShape
    = DictCall !Identifier ![DictShape]
    | DictCtor !CtorTag ![DictShape]
    | DictPap !Identifier ![DictShape]
    deriving (Eq, Ord, Show)

depth :: DictShape -> Int
depth shape = case shape of
    DictCall _ children -> 1 + maximum (0 : map depth children)
    DictCtor _ children -> 1 + maximum (0 : map depth children)
    DictPap _ children -> 1 + maximum (0 : map depth children)

-- | One evidence binding of a rebuilt recipe.
data RecipeBinding
    = BindCall !VarId !Identifier ![VarId]
    | BindCtor !VarId !CtorTag ![VarId]
    | BindPap !VarId !Identifier ![VarId]

-- | A recipe together with every local variable that builds it.
data Recipe = Recipe
    { recipeShape :: !DictShape
    , recipeEvidence :: !(Set VarId)
    }

type Env = Map VarId Recipe

data Request = Request !Identifier ![DictShape] !Identifier

data SpecState = SpecState
    { ssCache :: !(Map (Identifier, [DictShape]) Identifier)
    , ssCreated :: !(Map Identifier Int)
    , ssTotal :: !Int
    , ssQueue :: ![Request]
    , ssNames :: !(Set Identifier)
    , ssClones :: !(Map Identifier FunDecl)
    , ssMarked :: !(Set VarId)
    , ssSafe :: !(Set Identifier)
    , ssStats :: !SpecializeStats
    }

type Spec = State SpecState

specializeDictionaries :: CModule -> Either SpecializeError (CModule, SpecializeStats)
specializeDictionaries cmodule = do
    either (Left . SpecializeInvalid) Right (lintClosedLCNF cmodule)
    let declarations0 = cmoduleDeclarations cmodule
        names = Set.union (Map.keysSet declarations0) (Map.keysSet (cmoduleConstructors cmodule))
        safe = safePureBuilders declarations0
        start = SpecState Map.empty Map.empty 0 [] names Map.empty Set.empty safe mempty
        (declarations, final) = runState (run declarations0) start
        result = cmodule{cmoduleDeclarations = declarations}
    either (Left . SpecializeInvalidOutput) Right (lintClosedLCNF result)
    pure (result, ssStats final)

safePureBuilders :: Map Identifier FunDecl -> Set Identifier
safePureBuilders declarations = loop Set.empty
  where
    recursive =
        Set.union
            ( Set.fromList
                [ funName declaration
                | CyclicSCC members <- stronglyConnComp [(declaration, funName declaration, directTargets (funBody declaration)) | declaration <- Map.elems declarations]
                , declaration <- members
                ]
            )
            (Set.fromList [funName declaration | declaration <- Map.elems declarations, hasSelfLoopJoin (funBody declaration)])
    loop safe =
        let next =
                Set.fromList
                    [ name
                    | (name, declaration) <- Map.toList declarations
                    , Set.notMember name recursive
                    , safeCode safe (funBody declaration)
                    ]
         in if next == safe then safe else loop next
    safeCode safe code = case code of
        CLet _ value rest -> safeValue safe value && safeCode safe rest
        CLetRec {} -> False
        CJoin _ _ rhs body -> safeCode safe rhs && safeCode safe body
        CJump _ _ -> True
        CCase _ alternatives -> all (safeCode safe . altCode) alternatives
        CInc _ rest -> safeCode safe rest
        CDec _ rest -> safeCode safe rest
        CReturn _ -> True
        CTailCall target _ -> Set.member target safe
        CUnreachable -> False
    safeValue safe value = case value of
        LValArg _ -> True
        LValPap _ _ -> True
        LValClosure _ _ -> True
        LValCtor _ _ -> True
        LValProj _ _ -> True
        LValDirect target _ -> Set.member target safe
        LValPrim (LPrimPure operation) _ -> isTotalNonTrapping operation
        _ -> False
    altCode alt = case alt of
        AltCtor _ _ body -> body
        AltLit _ body -> body
        AltDefault body -> body
    directTargets code = case code of
        CLet _ value rest -> valueTargets value ++ directTargets rest
        CLetRec bindings rest -> concatMap (valueTargets . snd) bindings ++ directTargets rest
        CJoin _ _ rhs body -> directTargets rhs ++ directTargets body
        CCase _ alternatives -> concatMap (directTargets . altCode) alternatives
        CInc _ rest -> directTargets rest
        CDec _ rest -> directTargets rest
        CTailCall target _ -> [target]
        _ -> []
    valueTargets value = case value of
        LValDirect target _ -> [target]
        LValClosure _ body -> directTargets body
        _ -> []
    hasSelfLoopJoin code = case code of
        CLet _ value rest -> hasSelfLoopVal value || hasSelfLoopJoin rest
        CLetRec bindings rest -> any (hasSelfLoopVal . snd) bindings || hasSelfLoopJoin rest
        CJoin joinId _ rhs body -> jumpsTo joinId rhs || hasSelfLoopJoin rhs || hasSelfLoopJoin body
        CCase _ alternatives -> any (hasSelfLoopJoin . altCode) alternatives
        CInc _ rest -> hasSelfLoopJoin rest
        CDec _ rest -> hasSelfLoopJoin rest
        _ -> False
    hasSelfLoopVal value = case value of
        LValClosure _ body -> hasSelfLoopJoin body
        _ -> False
    jumpsTo joinId inner = case inner of
        CLet _ value rest -> jumpsToVal joinId value || jumpsTo joinId rest
        CLetRec bindings rest -> any (jumpsToVal joinId . snd) bindings || jumpsTo joinId rest
        CJoin _ _ rhs body -> jumpsTo joinId rhs || jumpsTo joinId body
        CJump target _ -> target == joinId
        CCase _ alternatives -> any (jumpsTo joinId . altCode) alternatives
        CInc _ rest -> jumpsTo joinId rest
        CDec _ rest -> jumpsTo joinId rest
        _ -> False
    jumpsToVal joinId value = case value of
        LValClosure _ body -> jumpsTo joinId body
        _ -> False

run :: Map Identifier FunDecl -> Spec (Map Identifier FunDecl)
run originals = do
    rewritten <- forM (Map.toAscList originals) $ \(name, declaration) -> do
        body <- processBody originals Map.empty (funBody declaration)
        pure (name, declaration{funBody = body})
    drain originals
    clones <- gets ssClones
    pure (Map.union (Map.fromList rewritten) clones)

drain :: Map Identifier FunDecl -> Spec ()
drain originals = do
    queue <- gets ssQueue
    case queue of
        [] -> pure ()
        Request target shapes name : rest -> do
            modify' (\state -> state{ssQueue = rest})
            case Map.lookup target originals of
                Just original -> buildClone originals original shapes name
                Nothing -> pure ()
            drain originals

record :: SpecializeStats -> Spec ()
record stats = modify' (\state -> state{ssStats = ssStats state <> stats})

-- | Rewrites a body, then removes the evidence bindings the rewrites left dead.
processBody :: Map Identifier FunDecl -> Env -> Code -> Spec Code
processBody decls env body = do
    modify' (\state -> state{ssMarked = Set.empty})
    rewritten <- rewrite decls env body
    marked <- gets ssMarked
    cleanup marked rewritten

buildClone :: Map Identifier FunDecl -> FunDecl -> [DictShape] -> Identifier -> Spec ()
buildClone decls original shapes name = do
    let count = funDictArity original
        dictionaries = map paramId (take count (funParams original))
        remaining = drop count (funParams original)
        firstFresh = 1 + maximum (0 : map unVarId (map paramId (funParams original) ++ binderIds (funBody original)))
        (roots, (_, bindings, recipes)) = runState (mapM materialize shapes) (firstFresh, [], Map.empty)
        substituted = renameCode (Map.fromList (zip dictionaries roots)) (funBody original)
        prefixed = foldr bindEvidence substituted bindings
        bindEvidence binding acc = case binding of
            BindCall v target children -> CLet (Param v RBoxed False) (LValDirect target (map AVar children)) acc
            BindCtor v tag children -> CLet (Param v RBoxed False) (LValCtor tag (map AVar children)) acc
            BindPap v target children -> CLet (Param v RBoxed False) (LValPap target (map AVar children)) acc
    body <- processBody decls recipes prefixed
    let clone =
            original
                { funName = name
                , funParams = remaining
                , funBody = body
                , funIsGlobal = null remaining
                , funDictArity = 0
                }
    modify' (\state -> state{ssClones = Map.insert name clone (ssClones state)})

-- | Rebuilds a recipe, children first, returning the root variable.
materialize :: DictShape -> State (Int, [RecipeBinding], Env) VarId
materialize shape = do
    childVars <- mapM materialize (shapeChildren shape)
    (next, bindings, recipes) <- get
    let v = VarId next
        evidence = Set.insert v (Set.unions [maybe Set.empty recipeEvidence (Map.lookup c recipes) | c <- childVars])
        binding = case shape of
            DictCall target _ -> BindCall v target childVars
            DictCtor tag _ -> BindCtor v tag childVars
            DictPap target _ -> BindPap v target childVars
    put (next + 1, bindings ++ [binding], Map.insert v (Recipe shape evidence) recipes)
    pure v
  where
    shapeChildren (DictCall _ children) = children
    shapeChildren (DictCtor _ children) = children
    shapeChildren (DictPap _ children) = children

binderIds :: Code -> [VarId]
binderIds code = case code of
    CLet param value rest -> paramId param : valueBinders value ++ binderIds rest
    CLetRec bindings rest -> concat [paramId param : valueBinders value | (param, value) <- bindings] ++ binderIds rest
    CJoin _ params rhs body -> map paramId params ++ binderIds rhs ++ binderIds body
    CCase _ alternatives -> concatMap alternativeBinders alternatives
    CInc _ rest -> binderIds rest
    CDec _ rest -> binderIds rest
    _ -> []
  where
    valueBinders value = case value of
        LValClosure params body -> map paramId params ++ binderIds body
        _ -> []
    alternativeBinders alternative = case alternative of
        AltCtor _ binders body -> binders ++ binderIds body
        AltLit _ body -> binderIds body
        AltDefault body -> binderIds body

-- | Replaces variable uses; binders are unique so nothing is captured.
renameCode :: Map VarId VarId -> Code -> Code
renameCode variables = go
  where
    var v = Map.findWithDefault v v variables
    arg argument = case argument of
        AVar v -> AVar (var v)
        _ -> argument
    go code = case code of
        CLet param value rest -> CLet param (renameValue value) (go rest)
        CLetRec bindings rest -> CLetRec [(param, renameValue value) | (param, value) <- bindings] (go rest)
        CJoin join params rhs body -> CJoin join params (go rhs) (go body)
        CJump join arguments -> CJump join (map arg arguments)
        CCase scrutinee alternatives -> CCase (var scrutinee) (map alternative alternatives)
        CReturn argument -> CReturn (arg argument)
        CTailCall target arguments -> CTailCall target (map arg arguments)
        CInc v rest -> CInc (var v) (go rest)
        CDec v rest -> CDec (var v) (go rest)
        CUnreachable -> CUnreachable
    alternative alt = case alt of
        AltCtor tag binders body -> AltCtor tag binders (go body)
        AltLit literal body -> AltLit literal (go body)
        AltDefault body -> AltDefault (go body)
    renameValue value = case value of
        LValArg argument -> LValArg (arg argument)
        LValApp function arguments -> LValApp (var function) (map arg arguments)
        LValDirect target arguments -> LValDirect target (map arg arguments)
        LValPap target arguments -> LValPap target (map arg arguments)
        LValClosure params body -> LValClosure params (go body)
        LValCtor tag arguments -> LValCtor tag (map arg arguments)
        LValProj index source -> LValProj index (var source)
        LValPrim operation arguments -> LValPrim operation (map arg arguments)
        LValReset source capacity -> LValReset (var source) capacity
        LValReuse token tag arguments -> LValReuse (var token) tag (map arg arguments)

lookupRecipe :: Env -> Arg -> Maybe Recipe
lookupRecipe env argument = case argument of
    AVar v -> Map.lookup v env
    _ -> Nothing

-- | Redirects a call at a specializable callee to its clone, dropping the
-- dictionary arguments.
-- A partial application keeps its evidence bindings: they run when the
-- application is built, and moving that into the clone would change when a
-- failing dictionary builder is noticed.
specialize :: Bool -> Map Identifier FunDecl -> Env -> Identifier -> [Arg] -> Spec (Maybe (Identifier, [Arg]))
specialize removesEvidence decls env target arguments = case Map.lookup target decls of
    Just callee
        | count > 0
        , length arguments >= count
        , Just recipes <- mapM (lookupRecipe env) (take count arguments) -> do
            let shapes = map recipeShape recipes
                evidence = Set.unions (map recipeEvidence recipes)
                succeed name = do
                    modify' (\state -> if removesEvidence then state{ssMarked = Set.union evidence (ssMarked state)} else state)
                    record mempty{rewrittenDictionaryCalls = 1}
                    pure (Just (name, drop count arguments))
                skip = record mempty{skippedDictionarySpecializations = 1} >> pure Nothing
            cache <- gets ssCache
            case Map.lookup (target, shapes) cache of
                Just name -> succeed name
                Nothing -> do
                    created <- gets (Map.findWithDefault 0 target . ssCreated)
                    total <- gets ssTotal
                    if any ((> maxShapeDepth) . depth) shapes || created >= maxClonesPerTarget || total >= maxClonesTotal
                        then skip
                        else do
                            name <- freshName target created
                            safe <- gets ssSafe
                            let cloneSafe = Set.member target safe && all (shapeSafe safe) shapes
                            modify'
                                ( \state ->
                                    state
                                        { ssCache = Map.insert (target, shapes) name (ssCache state)
                                        , ssCreated = Map.insert target (created + 1) (ssCreated state)
                                        , ssTotal = ssTotal state + 1
                                        , ssQueue = ssQueue state ++ [Request target shapes name]
                                        , ssNames = Set.insert name (ssNames state)
                                        , ssSafe = if cloneSafe then Set.insert name (ssSafe state) else ssSafe state
                                        }
                                )
                            record mempty{createdDictionarySpecializations = 1}
                            _ <- pure callee
                            succeed name
      where
        count = funDictArity callee
        shapeSafe safe shape = case shape of
            DictCall calleeName children -> Set.member calleeName safe && all (shapeSafe safe) children
            DictCtor _ children -> all (shapeSafe safe) children
            DictPap _ children -> all (shapeSafe safe) children
    _ -> pure Nothing

freshName :: Identifier -> Int -> Spec Identifier
freshName target start = do
    names <- gets ssNames
    let candidates = [Identifier (unIdentifier target <> Text.pack "$dict" <> Text.pack (show index)) | index <- [start ..]]
    pure (case [candidate | candidate <- candidates, Set.notMember candidate names] of
        candidate : _ -> candidate
        [] -> target)

rewrite :: Map Identifier FunDecl -> Env -> Code -> Spec Code
rewrite decls = go
  where
    forget vars env = foldr Map.delete env vars
    go env code = case code of
        CLet param value rest -> do
            (value', recipe) <- step env param value
            let env' = case recipe of
                    Just known -> Map.insert (paramId param) known env
                    Nothing -> Map.delete (paramId param) env
            CLet param value' <$> go env' rest
        CLetRec bindings rest -> do
            let inner = forget (map (paramId . fst) bindings) env
            bindings' <- mapM (\(param, value) -> (,) param <$> closureOnly value) bindings
            CLetRec bindings' <$> go inner rest
        CJoin join params rhs body -> CJoin join params <$> go (forget (map paramId params) env) rhs <*> go env body
        CCase scrutinee alternatives -> CCase scrutinee <$> mapM (alternative env) alternatives
        CInc v rest -> CInc v <$> go env rest
        CDec v rest -> CDec v <$> go env rest
        CTailCall target arguments -> do
            result <- specialize True decls env target arguments
            pure (maybe code (\(target', arguments') -> CTailCall target' arguments') result)
        _ -> pure code
    alternative env alt = case alt of
        AltCtor tag binders body -> AltCtor tag binders <$> go (forget binders env) body
        AltLit literal body -> AltLit literal <$> go env body
        AltDefault body -> AltDefault <$> go env body
    closureOnly value = case value of
        LValClosure params body -> LValClosure params <$> go Map.empty body
        _ -> pure value
    step env param value = case value of
        LValArg (AGlobal target)
            | Just callee <- Map.lookup target decls
            , null (funParams callee) ->
                pure (value, Just (Recipe (DictCall target []) (Set.singleton (paramId param))))
        LValArg (AVar source)
            | Just known <- Map.lookup source env ->
                pure (value, Just known{recipeEvidence = Set.insert (paramId param) (recipeEvidence known)})
        LValDirect target arguments -> do
            result <- specialize True decls env target arguments
            let (target', arguments') = fromMaybe (target, arguments) result
            pure (LValDirect target' arguments', recipeOf env param target' arguments')
        LValPap target captures -> do
            result <- specialize False decls env target captures
            let (target', captures') = fromMaybe (target, captures) result
            pure (LValPap target' captures', papRecipe env param target' captures')
        LValClosure params body -> do
            body' <- go Map.empty body
            pure (LValClosure params body', Nothing)
        LValCtor tag arguments -> pure (value, constructorRecipe env param tag arguments)
        _ -> pure (value, Nothing)

-- | A call is a recipe when every argument is one.
recipeOf :: Env -> Param -> Identifier -> [Arg] -> Maybe Recipe
recipeOf env param target arguments = do
    recipes <- mapM (lookupRecipe env) arguments
    pure (Recipe (DictCall target (map recipeShape recipes)) (Set.insert (paramId param) (Set.unions (map recipeEvidence recipes))))

-- | A partial application is a recipe when every capture is one.
papRecipe :: Env -> Param -> Identifier -> [Arg] -> Maybe Recipe
papRecipe env param target captures = do
    recipes <- mapM (lookupRecipe env) captures
    pure (Recipe (DictPap target (map recipeShape recipes)) (Set.insert (paramId param) (Set.unions (map recipeEvidence recipes))))

-- | A constructor is a recipe when every field is one.
constructorRecipe :: Env -> Param -> CtorTag -> [Arg] -> Maybe Recipe
constructorRecipe env param tag arguments = do
    recipes <- mapM (lookupRecipe env) arguments
    pure (Recipe (DictCtor tag (map recipeShape recipes)) (Set.insert (paramId param) (Set.unions (map recipeEvidence recipes))))

-- | Drops marked evidence bindings nothing uses any more, bottom-up.
cleanup :: Set VarId -> Code -> Spec Code
cleanup marked code0 = do
    safe <- gets ssSafe
    go safe code0
  where
    go safe code = case code of
        CLet param value rest -> do
            rest' <- go safe rest
            if Set.member (paramId param) marked && removable safe value && Set.notMember (paramId param) (freeVariablesCode rest')
                then record mempty{removedDictionaryBindings = 1} >> pure rest'
                else do
                    value' <- cleanValue safe value
                    pure (CLet param value' rest')
        CLetRec bindings rest -> CLetRec <$> mapM (\(param, value) -> (,) param <$> cleanValue safe value) bindings <*> go safe rest
        CJoin join params rhs body -> CJoin join params <$> go safe rhs <*> go safe body
        CCase scrutinee alternatives -> CCase scrutinee <$> mapM (alternative safe) alternatives
        CInc v rest -> CInc v <$> go safe rest
        CDec v rest -> CDec v <$> go safe rest
        _ -> pure code
    alternative safe alt = case alt of
        AltCtor tag binders body -> AltCtor tag binders <$> go safe body
        AltLit literal body -> AltLit literal <$> go safe body
        AltDefault body -> AltDefault <$> go safe body
    cleanValue safe value = case value of
        LValClosure params body -> LValClosure params <$> go safe body
        _ -> pure value
    removable safe value = case value of
        LValDirect target _ -> Set.member target safe
        LValArg _ -> True
        LValCtor _ _ -> True
        LValPap _ _ -> True
        _ -> False
