{-# LANGUAGE DeriveFunctor #-}
{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-11-29
-- modified: 2026-12-23

module Evaluation.Eval (
    instantiateClosure,
    evaluate,
    insertWheres,
    executeIO,
    vApp,
) where

import AST (CaseBranch (..), Clause (..), Expression (..), Guard (..), GuardedRhs (..), Identifier (..), Literal (..), Pattern (..), PrimOp (..), QuotientConstant (..), Statement (..), Visibility (..), quotientArity)
import qualified Data.Text as Text
import qualified Data.Text.IO as TextIO
import Evaluation.Primitive (applyPrimOp, primitiveArity, valueToText)
import Evaluation.Value (Closure (..), Environment, Neutral (..), Value (..), castsAreErased, insertVar, lookupVar, unwrapGlued)
import LiteralSemantics (literalPatternMatches)
import PatternMatch (compileClauses)
import System.IO (hFlush, stdout)

instantiateClosure :: Closure -> Value -> Value
instantiateClosure (Closure param body env) arg =
    evaluate (insertVar param arg env) body

-- | evaluation into the semantic value domain.
evaluate :: Environment -> Expression -> Value
evaluate env expression = case expression of
    Variable ident ->
        lookupVar ident env
    Universe n ->
        VUniverse n
    Annotation term _ ->
        evaluate env term
    Let param _ defExpr body ->
        let defVal = evaluate env defExpr
         in evaluate (insertVar param defVal env) body
    Lambda vis param mType body ->
        VLambda vis param (fmap (evaluate env) mType) (Closure param body env)
    Pi vis param dom codom ->
        VPi vis param (evaluate env dom) (Closure param codom env)
    Application vis fn arg ->
        vApp vis (evaluate env fn) (evaluate env arg)
    Projection term field ->
        vApp Explicit (lookupVar field env) (evaluate env term)
    RecordLiteral name fields ->
        let constructor = lookupVar (Identifier ("mk" <> unIdentifier name)) env
         in foldl (vApp Explicit) constructor (map (evaluate env . snd) fields)
    Literal literal -> VLit literal
    PrimType primitiveType -> VPrimType primitiveType
    PrimOp operation -> VPrimOp operation []
    Tuple [] -> VCon (Identifier "Unit") []
    Tuple [e] -> evaluate env e
    Tuple (e : es) ->
        VCon (Identifier "Pair") [(Explicit, evaluate env e), (Explicit, evaluate env (Tuple es))]
    Case target _ branches ->
        evalCase env (evaluate env target) branches
    Identity ->
        VPrimIdentity []
    Reflexivity ->
        VPrimReflexivity []
    J
        | castsAreErased env -> evaluate env erasedCast
        | otherwise -> VPrimJ []
    Quotient constant ->
        VPrimQuotient constant []
    VoidType ->
        VVoidType
    Abort ->
        VPrimAbort []
    ByRun b ->
        VNeutral (NByRun (evaluate env b))
    Hole h ->
        VNeutral (NHole h)
    MetaVar i ->
        VNeutral (NMetaVar i)
    Located _ e ->
        evaluate env e

data MatchResult a
    = Matched a
    | MatchFailed
    | MatchStuck
    deriving (Functor)

{- | the path eliminator as a run sees it: a function of its six arguments that returns the base case.
an identity proof has no content at run time, so moving a value along it changes nothing.
-}
erasedCast :: Expression
erasedCast = foldr (\name body -> Lambda Explicit name Nothing body) (Variable baseCase) parameters
  where
    parameters = map (Identifier . ("cast#" <>)) ["type", "left", "motive", "base", "right", "proof"]
    baseCase = Identifier "cast#base"

{- | the value a match on reflexivity reads in a run.
a proof that is not reflexivity itself, such as the proof from soundness of a quotient, has no
content at run time, so a branch for reflexivity that names nothing applies to it as it would
to reflexivity. outside a run, and for every other value, the scrutinee is kept.
-}
runScrutinee :: Environment -> Value -> [CaseBranch] -> Value
runScrutinee env targetVal branches
    | castsAreErased env && any matchesReflexivity branches && isProofValue = VRefl placeholder placeholder
    | otherwise = targetVal
  where
    placeholder = VNeutral (NHole Nothing)
    -- | tells whether a branch is the reflexivity pattern that binds nothing.
    matchesReflexivity (CaseBranch pat _ _) = case pat of
        PatCon (Identifier "Refl") [] -> True
        _ -> False
    -- | tells whether the scrutinee is a proof that is not reflexivity.
    isProofValue = case unwrapGlued targetVal of
        VPrimQuotient QuotientSound _ -> True
        VNeutral _ -> True
        _ -> False

evalCase :: Environment -> Value -> [CaseBranch] -> Value
evalCase env targetVal branches =
    case matchBranches env (runScrutinee env targetVal branches) branches of
        Matched res -> res
        _ -> VNeutral (NCase (stuckNeutral targetVal) branches env)

stuckNeutral :: Value -> Neutral
stuckNeutral (VNeutral neu) = neu
stuckNeutral (VGlued neu _) = neu
stuckNeutral other = NStuck other

matchBranches :: Environment -> Value -> [CaseBranch] -> MatchResult Value
matchBranches _ _ [] = MatchFailed
matchBranches env value (CaseBranch pat rhss wheres : branches) =
    case tryMatch pat value of
        Matched bindings ->
            let envWithBindings = insertBindings env bindings
                envWithWheres = insertWheres envWithBindings wheres
             in case evalGuards envWithWheres rhss of
                    Matched result -> Matched result
                    MatchFailed -> matchBranches env value branches
                    MatchStuck -> MatchStuck
        MatchFailed -> matchBranches env value branches
        MatchStuck -> MatchStuck

insertWheres :: Environment -> [Statement] -> Environment
insertWheres env [] = env
insertWheres env statements = env'
  where
    env' = foldl insertOne env statements
    insertOne acc (Definition True name _ _) =
        insertVar name (VNeutral (NVar name)) acc
    insertOne acc (Definition False name _ defExpr) =
        insertVar name (evaluate env' defExpr) acc
    insertOne acc (FunctionDefinition True name _ _) =
        insertVar name (VNeutral (NVar name)) acc
    insertOne acc (FunctionDefinition False name mType clauses) =
        insertVar name (evaluate env' (compileClauses mType clauses)) acc
    insertOne acc (FunctionClause clause) =
        insertVar (clauseName clause) (evaluate env' (compileClauses Nothing [clause])) acc
    insertOne acc _ = acc

evalGuards :: Environment -> [GuardedRhs] -> MatchResult Value
evalGuards _ [] = MatchFailed
evalGuards env (GuardedRhs guards body : rest) =
    case allGuardsTrue env guards of
        Matched updatedEnv -> Matched (evaluate updatedEnv body)
        MatchFailed -> evalGuards env rest
        MatchStuck -> MatchStuck

allGuardsTrue :: Environment -> [Guard] -> MatchResult Environment
allGuardsTrue env [] = Matched env
allGuardsTrue env (BoolGuard cond : guards) =
    case unwrapGlued (evaluate env cond) of
        VCon (Identifier "True") [] -> allGuardsTrue env guards
        VCon (Identifier "False") [] -> MatchFailed
        _ -> MatchStuck
allGuardsTrue env (PatGuard pat expr : guards) =
    case tryMatch pat (evaluate env expr) of
        Matched bindings -> allGuardsTrue (insertBindings env bindings) guards
        MatchFailed -> MatchFailed
        MatchStuck -> MatchStuck

insertBindings :: Environment -> [(Identifier, Value)] -> Environment
insertBindings env bindings = foldr insertOne env bindings
  where
    insertOne (name, value) currentEnvironment = insertVar name value currentEnvironment

tryMatch :: Pattern -> Value -> MatchResult [(Identifier, Value)]
tryMatch PatWild _ = Matched []
tryMatch (PatVar name) value = Matched [(name, value)]
tryMatch (PatAs name pat) value =
    case tryMatch pat value of
        Matched bindings -> Matched ((name, value) : bindings)
        MatchFailed -> MatchFailed
        MatchStuck -> MatchStuck
tryMatch (PatLit (LitString expectedText)) value = matchStringText expectedText value
tryMatch (PatLit literal) value = case unwrapGlued value of
    VLit valueLiteral
        | literalPatternMatches literal valueLiteral -> Matched []
        | otherwise -> MatchFailed
    VNeutral _ -> MatchStuck
    _ -> MatchFailed
tryMatch (PatCon constructor patterns) value =
    case (constructor, patterns, unwrapGlued value) of
        (Identifier "[]", [], VLit (LitString stringValue))
            | Text.null stringValue -> Matched []
            | otherwise -> MatchFailed
        (Identifier ":", [headPattern, tailPattern], VLit (LitString stringValue)) ->
            case Text.uncons stringValue of
                Just (character, rest) ->
                    zipWithMatched tryMatch [headPattern, tailPattern] [VLit (LitChar character), VLit (LitString rest)]
                Nothing -> MatchFailed
        (Identifier "Refl", _, VRefl typeA x)
            | null patterns -> Matched []
            | length patterns == 2 -> zipWithMatched tryMatch patterns [typeA, x]
            | otherwise -> MatchFailed
        (Identifier "Refl", _, VPrimQuotient QuotientSound _) -> MatchStuck
        (_, _, VCon actualConstructor args)
            | actualConstructor == constructor ->
                let explicitArgs = [argument | (Explicit, argument) <- args]
                 in if length explicitArgs == length patterns
                        then zipWithMatched tryMatch patterns explicitArgs
                        else MatchFailed
            | otherwise -> MatchFailed
        (_, _, VNeutral _) -> MatchStuck
        _ -> MatchFailed
tryMatch (PatTuple []) value = case unwrapGlued value of
    VCon (Identifier "Unit") [] -> Matched []
    VNeutral _ -> MatchStuck
    _ -> MatchFailed
tryMatch (PatTuple [pat]) value = tryMatch pat value
tryMatch (PatTuple (pat : patterns)) value =
    let restPattern = case patterns of
            [nextPattern] -> nextPattern
            _ -> PatTuple patterns
     in case unwrapGlued value of
            VCon (Identifier "Pair") args ->
                let explicitArgs = [argument | (Explicit, argument) <- args]
                 in if length explicitArgs == 2
                        then zipWithMatched tryMatch [pat, restPattern] explicitArgs
                        else MatchFailed
            VNeutral _ -> MatchStuck
            _ -> MatchFailed
tryMatch (PatList []) value = tryMatch (PatCon (Identifier "[]") []) value
tryMatch (PatList (pat : patterns)) value =
    tryMatch (PatCon (Identifier ":") [pat, PatList patterns]) value

matchStringText :: Text.Text -> Value -> MatchResult [(Identifier, Value)]
matchStringText expected value = case unwrapGlued value of
    VLit (LitString actual)
        | expected == actual -> Matched []
        | otherwise -> MatchFailed
    VCon (Identifier "[]") args
        | null [v | (Explicit, v) <- args] ->
            if Text.null expected then Matched [] else MatchFailed
        | otherwise -> MatchFailed
    VCon (Identifier ":") args ->
        case [v | (Explicit, v) <- args] of
            [headVal, tailVal] -> case Text.uncons expected of
                Nothing -> MatchFailed
                Just (c, rest) -> case unwrapGlued headVal of
                    VLit (LitChar actualChar)
                        | c == actualChar -> matchStringText rest tailVal
                        | otherwise -> MatchFailed
                    VNeutral _ -> MatchStuck
                    _ -> MatchFailed
            _ -> MatchFailed
    VNeutral _ -> MatchStuck
    _ -> MatchFailed

zipWithMatched :: (a -> b -> MatchResult [c]) -> [a] -> [b] -> MatchResult [c]
zipWithMatched _ [] [] = Matched []
zipWithMatched function (first : remainingFirst) (second : remainingSecond) =
    case function first second of
        Matched result ->
            case zipWithMatched function remainingFirst remainingSecond of
                Matched remainingResults -> Matched (result ++ remainingResults)
                MatchFailed -> MatchFailed
                MatchStuck -> MatchStuck
        MatchFailed -> MatchFailed
        MatchStuck -> MatchStuck
zipWithMatched _ _ _ = MatchFailed

-- | semantic function application.
vApp :: Visibility -> Value -> Value -> Value
vApp visibility function argument = case function of
    VGlued neu unfolded ->
        VGlued (NApp neu visibility argument) (vApp visibility unfolded argument)
    VLambda _ _ _ closure ->
        instantiateClosure closure argument
    VCon constructor args ->
        let allArgs = args ++ [(visibility, argument)]
         in case fuseListConstructor constructor allArgs of
                Just packed -> packed
                Nothing -> VCon constructor allArgs
    VPrimOp operation args ->
        appendAndApply (primitiveArity operation) (VPrimOp operation) (applyPrimOp (vApp Explicit) operation) args argument
    VPrimJ args ->
        appendAndApply 6 VPrimJ applyJ args argument
    VPrimIdentity args ->
        appendAndApply 3 VPrimIdentity applyIdentity args argument
    VPrimReflexivity args ->
        appendAndApply 2 VPrimReflexivity applyReflexivity args argument
    VPrimAbort args ->
        appendAndApply 2 VPrimAbort applyAbort args argument
    VPrimQuotient constant args -> applyQuotient constant args argument
    VNeutral neutral -> VNeutral (NApp neutral visibility argument)
    other -> VNeutral (NApp (NStuck other) visibility argument)
  where
    appendAndApply arity rebuild fire args nextArgument =
        let updatedArgs = args ++ [nextArgument]
         in if length updatedArgs == arity then fire updatedArgs else rebuild updatedArgs
    applyJ [typeA, x, motive, baseCase, y, proof] = evalJ typeA x motive baseCase y proof
    applyJ args = VPrimJ args
    applyIdentity [typeA, x, y] = VId typeA x y
    applyIdentity args = VPrimIdentity args
    applyReflexivity [typeA, x] = VRefl typeA x
    applyReflexivity args = VPrimReflexivity args
    applyAbort [ty, value] = evalAbort ty value
    applyAbort args = VPrimAbort args

{- | applies a quotient constant to one more argument.

a constant that already has all its arguments is a finished term: a class, a
type or a proof, so a further argument leaves it stuck. only a lift can
compute, and it does so when it receives its last argument.
-}
applyQuotient :: QuotientConstant -> [Value] -> Value -> Value
applyQuotient constant args argument
    | length args >= quotientArity constant = VNeutral (NApp (NStuck (VPrimQuotient constant args)) Explicit argument)
    | constant == QuotientLift && length updated == quotientArity constant = evalQuotientLift updated
    | otherwise = VPrimQuotient constant updated
  where
    updated = args ++ [argument]

{- | computes a lift on a class built by the constructor of classes.

the function is applied to the element the class was made of. a class that is
not yet built, such as a variable or a stuck term, keeps the lift stuck, and
the respect proof is carried along but never inspected.
-}
evalQuotientLift :: [Value] -> Value
evalQuotientLift args = case args of
    [carrier, relation, target, function, respect, quotient] -> case unwrapGlued quotient of
        VPrimQuotient QuotientMake [_, _, element] -> vApp Explicit function element
        _ -> VNeutral (NQuotLift carrier relation target function respect (stuckNeutral quotient))
    _ -> VPrimQuotient QuotientLift args

fuseListConstructor :: Identifier -> [(Visibility, Value)] -> Maybe Value
fuseListConstructor (Identifier ":") args =
    case [v | (Explicit, v) <- args] of
        [VLit (LitChar c), VLit (LitString s)] -> Just (VLit (LitString (Text.cons c s)))
        [VLit (LitChar c), VCon (Identifier "[]") tailArgs]
            | null [v | (Explicit, v) <- tailArgs] -> Just (VLit (LitString (Text.singleton c)))
        _ -> Nothing
fuseListConstructor _ _ = Nothing

evalJ :: Value -> Value -> Value -> Value -> Value -> Value -> Value
evalJ typeA x motiveP baseCaseD y proof =
    case unwrapGlued proof of
        VRefl _ _ -> baseCaseD
        _ -> VNeutral (NJ typeA x motiveP baseCaseD y (stuckNeutral proof))

-- | interprets a suspended semantic IO action in the host IO monad.
executeIO :: Value -> IO Value
executeIO val = case unwrapGlued val of
    VPrimOp IOPure [_, x] -> pure x
    VPrimOp IOBind [_, _, ma, k] -> do
        a <- executeIO ma
        executeIO (vApp Explicit k a)
    VPrimOp IOPutStr [s] ->
        case valueToText s of
            Just t -> do
                TextIO.putStr t
                hFlush stdout
                pure (VCon (Identifier "Unit") [])
            Nothing -> fail "primIOPutStr: expected String"
    VPrimOp IOPutStrLn [s] ->
        case valueToText s of
            Just t -> do
                TextIO.putStrLn t
                pure (VCon (Identifier "Unit") [])
            Nothing -> fail "primIOPutStrLn: expected String"
    VPrimOp IOGetLine [] ->
        VLit . LitString <$> TextIO.getLine
    VPrimOp IOReadFile [pathVal] ->
        case valueToText pathVal of
            Just path -> VLit . LitString <$> TextIO.readFile (Text.unpack path)
            Nothing -> fail "primIOReadFile: expected String path"
    VPrimOp IOWriteFile [pathVal, contentsVal] ->
        case (valueToText pathVal, valueToText contentsVal) of
            (Just path, Just contents) -> do
                TextIO.writeFile (Text.unpack path) contents
                pure (VCon (Identifier "Unit") [])
            _ -> fail "primIOWriteFile: expected String path and contents"
    other ->
        fail ("Expected an IO action, but encountered: " <> show other)

evalAbort :: Value -> Value -> Value
evalAbort ty v = VNeutral (NAbort ty (stuckNeutral v))
