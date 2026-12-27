{-# LANGUAGE DeriveFunctor #-}
{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-11-29
-- modified: 2026-12-27

module Evaluation.Eval (
    instantiateClosure,
    evaluate,
    insertWheres,
    executeIO,
    vApp,
) where

import AST (AccessConstant (..), CaseBranch (..), Expression (..), Guard (..), GuardedRhs (..), Identifier (..), Literal (..), Pattern (..), PrimOp (..), QuotientConstant (..), Statement (..), Visibility (..), accessArity, explicitPatterns, hiddenPatternNames, quotientArity)
import Data.Maybe (mapMaybe)
import qualified Data.Set as Set
import qualified Data.Text as Text
import qualified Data.Text.IO as TextIO
import Evaluation.LocalBlock (LocalDefinition (..), localDefinition, recursiveNames, statementsBehind)
import Evaluation.Primitive (applyPrimOp, primitiveArity, valueToText)
import Evaluation.Value (
    Closure (..),
    Environment,
    Neutral (..),
    RunBlocker (..),
    RunBlockerSearch (..),
    Value (..),
    castsAreErased,
    insertVar,
    lookupVar,
    proofConstructorArity,
    searchRunBlockers,
    skippedFieldMessage,
    skippedFieldValue,
    unwrapGlued,
 )
import LiteralSemantics (literalPatternMatches)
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
    Case target motive branches ->
        evalCase env (evaluate env target) motive branches
    Identity ->
        VPrimIdentity []
    Reflexivity ->
        VPrimReflexivity []
    J
        | castsAreErased env -> evaluate env erasedCast
        | otherwise -> VPrimJ []
    Quotient constant ->
        VPrimQuotient constant []
    Axiom constant ->
        VAxiom constant
    Access AccessFix
        | castsAreErased env -> VPrimAccessRun []
        | otherwise -> VPrimAccess AccessFix []
    Access constant ->
        VPrimAccess constant []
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

evalCase :: Environment -> Value -> Maybe (Identifier, Expression) -> [CaseBranch] -> Value
evalCase env targetVal motive branches =
    case matchBranches env targetVal branches of
        Matched res -> res
        _ ->
            let resultType = fmap (\(binder, motiveType) -> evaluate (insertVar binder targetVal env) motiveType) motive
             in VNeutral (NCase (caseScrutinee targetVal) resultType branches env)

-- | preserves glued unfoldings on stuck case scrutinees so conversion can inspect them.
caseScrutinee :: Value -> Neutral
caseScrutinee (VNeutral neu) = neu
caseScrutinee other = NStuck other

stuckNeutral :: Value -> Neutral
stuckNeutral (VNeutral neu) = neu
stuckNeutral (VGlued neu _) = neu
stuckNeutral other = NStuck other

matchBranches :: Environment -> Value -> [CaseBranch] -> MatchResult Value
matchBranches _ _ [] = MatchFailed
matchBranches env value (CaseBranch pat rhss wheres : branches) =
    case tryMatch env pat value of
        Matched bindings ->
            let envWithBindings = insertBindings env bindings
                envWithWheres = insertWheres envWithBindings wheres
             in case evalGuards envWithWheres rhss of
                    Matched result -> Matched result
                    MatchFailed -> matchBranches env value branches
                    MatchStuck -> MatchStuck
        MatchFailed -> matchBranches env value branches
        MatchStuck -> MatchStuck

{- | brings a block of local definitions into scope.

the value of a definition that is partial or that calls itself is folded: it keeps the block and the
values around it, so two of them are equal only when what they captured is equal. a partial one has no other
value, since the checker never unfolds it. every other definition is its body, and a run, which compares
nothing, takes every definition as its body.
-}
insertWheres :: Environment -> [Statement] -> Environment
insertWheres env statements = inner
  where
    inner = foldl insertOne env (mapMaybe localDefinition statements)
    insertOne scope definition = insertVar (localName definition) (localValue definition) scope
    localValue definition
        | castsAreErased env = value
        | localIsPartial definition = VNeutral folded
        | Set.member name recursive = VGlued folded value
        | otherwise = value
      where
        name = localName definition
        value = evaluate inner (localBody definition)
        folded = NLocal name (statementsBehind name statements) env
    recursive = recursiveNames statements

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
    case tryMatch env pat (evaluate env expr) of
        Matched bindings -> allGuardsTrue (insertBindings env bindings) guards
        MatchFailed -> MatchFailed
        MatchStuck -> MatchStuck

insertBindings :: Environment -> [(Identifier, Value)] -> Environment
insertBindings env bindings = foldr insertOne env bindings
  where
    insertOne (name, value) currentEnvironment = insertVar name value currentEnvironment

{- | matches a value against a pattern and returns what the pattern binds.

a match fails only when the value shows another constructor or another literal. every other value that
does not match, such as a primitive operation on a variable, may still turn into one that does, so the
match waits for it and no later branch is taken.
-}
tryMatch :: Environment -> Pattern -> Value -> MatchResult [(Identifier, Value)]
tryMatch _ PatWild _ = Matched []
tryMatch _ (PatVar name) value = Matched [(name, value)]
tryMatch env (PatAs name pat) value =
    case tryMatch env pat value of
        Matched bindings -> Matched ((name, value) : bindings)
        MatchFailed -> MatchFailed
        MatchStuck -> MatchStuck
tryMatch _ (PatLit (LitString expectedText)) value = matchStringText expectedText value
tryMatch _ (PatLit literal) value = case unwrapGlued value of
    VLit valueLiteral
        | literalPatternMatches literal valueLiteral -> Matched []
        | otherwise -> MatchFailed
    _ -> MatchStuck
tryMatch env (PatHidden name) value = tryMatch env (PatVar name) value
tryMatch env (PatCon constructor arguments) value
    | Just arity <- skippedProofArity env constructor patterns =
        withHiddenFields hidden (map (const skippedFieldValue) hidden) (matchSkippedProof env patterns arity)
    | otherwise = case (constructor, patterns, unwrapGlued value) of
        (Identifier "[]", [], VLit (LitString stringValue))
            | Text.null stringValue -> Matched []
            | otherwise -> MatchFailed
        (Identifier ":", [headPattern, tailPattern], VLit (LitString stringValue)) ->
            case Text.uncons stringValue of
                Just (character, rest) ->
                    zipWithMatched (tryMatch env) [headPattern, tailPattern] [VLit (LitChar character), VLit (LitString rest)]
                Nothing -> MatchFailed
        (Identifier "Refl", _, VRefl typeA x)
            | null patterns -> Matched []
            | length patterns == 2 -> zipWithMatched (tryMatch env) patterns [typeA, x]
        (_, _, VCon actualConstructor args)
            | actualConstructor == constructor -> withHiddenFields hidden [argument | (visibility, argument) <- args, visibility /= Explicit] (zipWithMatched (tryMatch env) patterns [argument | (Explicit, argument) <- args])
            | otherwise -> MatchFailed
        _ -> MatchStuck
  where
    patterns = explicitPatterns arguments
    hidden = hiddenPatternNames arguments
tryMatch _ (PatTuple []) value = case unwrapGlued value of
    VCon (Identifier "Unit") [] -> Matched []
    _ -> MatchStuck
tryMatch env (PatTuple [pat]) value = tryMatch env pat value
tryMatch env (PatTuple (pat : patterns)) value =
    let restPattern = case patterns of
            [nextPattern] -> nextPattern
            _ -> PatTuple patterns
     in case unwrapGlued value of
            VCon (Identifier "Pair") args -> zipWithMatched (tryMatch env) [pat, restPattern] [argument | (Explicit, argument) <- args]
            _ -> MatchStuck
tryMatch env (PatList []) value = tryMatch env (PatCon (Identifier "[]") []) value
tryMatch env (PatList (pat : patterns)) value =
    tryMatch env (PatCon (Identifier ":") [pat, PatList patterns]) value

{- | adds the hidden fields of a constructor to what its other fields bind.
the hidden arguments of a value start with the parameters of the datatype, which a pattern does not
name, so the names stand for the last ones. a value without them cannot be read by the branch: the
match is stuck, and no name is left free for another match to bind.
-}
withHiddenFields :: [Identifier] -> [Value] -> MatchResult [(Identifier, Value)] -> MatchResult [(Identifier, Value)]
withHiddenFields names values matched = case matched of
    Matched bindings
        | parameterCount < 0 -> MatchStuck
        | otherwise -> Matched (zip names (drop parameterCount values) ++ bindings)
    _ -> matched
  where
    parameterCount = length values - length names

{- | tells how many fields a pattern has when a run skips the proof it is matched against.
a run never evaluates a proof, so the match on reflexivity and on the only constructor of a
proposition is decided by the declaration. reflexivity keeps no field at run time and may be
written with its type and end, and a constructor of the table lists its number of fields. every
other constructor reads its value.
-}
skippedProofArity :: Environment -> Identifier -> [Pattern] -> Maybe Int
skippedProofArity env constructor patterns
    | constructor == Identifier "Refl" && castsAreErased env && length patterns `elem` [0, 2] = Just (length patterns)
    | otherwise = proofConstructorArity constructor env

{- | matches the patterns of a proof that is skipped, without looking at the proof.
every field is a value that cannot be read, and a pattern list that does not fit the declaration takes
no branch.
-}
matchSkippedProof :: Environment -> [Pattern] -> Int -> MatchResult [(Identifier, Value)]
matchSkippedProof env patterns arity = zipWithMatched (tryMatch env) patterns (replicate arity skippedFieldValue)

-- | matches a text against a value character by character, by the same rule.
matchStringText :: Text.Text -> Value -> MatchResult [(Identifier, Value)]
matchStringText expected value = case unwrapGlued value of
    VLit (LitString actual)
        | expected == actual -> Matched []
        | otherwise -> MatchFailed
    VCon (Identifier "[]") _
        | Text.null expected -> Matched []
        | otherwise -> MatchFailed
    VCon (Identifier ":") args
        | [headVal, tailVal] <- [v | (Explicit, v) <- args] -> case (Text.uncons expected, unwrapGlued headVal) of
            (Nothing, _) -> MatchFailed
            (Just (c, rest), VLit (LitChar actualChar))
                | c == actualChar -> matchStringText rest tailVal
                | otherwise -> MatchFailed
            _ -> MatchStuck
    _ -> MatchStuck

-- | matches the fields from left to right. the first one that fails or waits decides, and so does a missing field, which waits.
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
zipWithMatched _ _ _ = MatchStuck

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
    VPrimAccess constant args -> applyAccess constant args argument
    VPrimAccessRun args -> applyAccessRun args argument
    VPrimAccessRec carrier relation motive functional args -> applyAccessRec carrier relation motive functional args argument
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

{- | applies an accessibility constant to one more argument.

both accessibility constants stay stuck in conversion, and a full six-argument
application of the recursor builds a neutral eliminator term.
-}
applyAccess :: AccessConstant -> [Value] -> Value -> Value
applyAccess constant args argument
    | length args >= accessArity constant = VNeutral (NApp (NStuck (VPrimAccess constant args)) Explicit argument)
    | constant == AccessFix, [a, r, c, f, x] <- args = VNeutral (NAccessFix a r c f x argument)
    | otherwise = VPrimAccess constant (args ++ [argument])

{- | applies the runtime accessibility recursor to one more argument.

the accessibility proof in the sixth position is never forced or inspected; once
all six arguments are present, evaluation invokes the functional on the point
with a fresh recursive callback.
-}
applyAccessRun :: [Value] -> Value -> Value
applyAccessRun [carrier, relation, motive, functional, point] _proof =
    runAccessFix carrier relation motive functional point
applyAccessRun args argument = VPrimAccessRun (args ++ [argument])

{- | applies the recursive callback of the runtime accessibility recursor.

the relation proof in the second position is never forced or inspected; once a
smaller point and its proof are supplied, evaluation steps again through the
functional.
-}
applyAccessRec :: Value -> Value -> Value -> Value -> [Value] -> Value -> Value
applyAccessRec carrier relation motive functional [] point =
    VPrimAccessRec carrier relation motive functional [point]
applyAccessRec carrier relation motive functional [point] _relationProof =
    runAccessFix carrier relation motive functional point
applyAccessRec carrier relation motive functional args argument =
    VNeutral (NApp (NStuck (VPrimAccessRec carrier relation motive functional args)) Explicit argument)

{- | steps the runtime accessibility recursor once by applying the functional
to the point and a fresh recursive callback.
-}
runAccessFix :: Value -> Value -> Value -> Value -> Value -> Value
runAccessFix carrier relation motive functional point =
    vApp Explicit (vApp Explicit functional point) (VPrimAccessRec carrier relation motive functional [])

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

-- | interprets a suspended semantic IO action without forcing a known stuck unfolding.
executeIO :: Value -> IO Value
executeIO (VGlued neutral unfolded) = case gluedRunBlocker neutral of
    Just blocker -> fail (stuckActionFailure blocker)
    Nothing -> executeIO unfolded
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
            Nothing -> fail (primitiveFailure "primIOPutStr: expected String" [s])
    VPrimOp IOPutStrLn [s] ->
        case valueToText s of
            Just t -> do
                TextIO.putStrLn t
                pure (VCon (Identifier "Unit") [])
            Nothing -> fail (primitiveFailure "primIOPutStrLn: expected String" [s])
    VPrimOp IOGetLine [] ->
        VLit . LitString <$> TextIO.getLine
    VPrimOp IOReadFile [pathVal] ->
        case valueToText pathVal of
            Just path -> VLit . LitString <$> TextIO.readFile (Text.unpack path)
            Nothing -> fail (primitiveFailure "primIOReadFile: expected String path" [pathVal])
    VPrimOp IOWriteFile [pathVal, contentsVal] ->
        case (valueToText pathVal, valueToText contentsVal) of
            (Just path, Just contents) -> do
                TextIO.writeFile (Text.unpack path) contents
                pure (VCon (Identifier "Unit") [])
            _ -> fail (primitiveFailure "primIOWriteFile: expected String path and contents" [pathVal, contentsVal])
    other -> fail (ioActionFailure other)

-- | finds a primitive or skipped-field blocker without forcing a glued unfolding.
gluedRunBlocker :: Neutral -> Maybe RunBlocker
gluedRunBlocker neutral = case searchRunBlockers [VNeutral neutral] of
    RunBlockerFound blocker@(StuckPrimitive _) -> Just blocker
    RunBlockerFound SkippedProofField -> Just SkippedProofField
    RunBlockerExhausted (Just blocker@(StuckPrimitive _)) -> Just blocker
    RunBlockerExhausted (Just SkippedProofField) -> Just SkippedProofField
    _ -> Nothing

{- | words the failure of an io primitive whose argument is not the text it needs.
a skipped proof field keeps its dedicated error, while a stuck operation or variable head is named.
the bounded search never enters a closure or an environment.
-}
primitiveFailure :: String -> [Value] -> String
primitiveFailure message arguments = case searchRunBlockers arguments of
    RunBlockerFound blocker -> primitiveBlockerFailure message blocker
    RunBlockerAbsent -> message
    RunBlockerExhausted (Just blocker) -> primitiveBlockerFailure message blocker
    RunBlockerExhausted Nothing -> message ++ " (stuck value could not be inspected)"

-- | describes an unexpected action without showing its captured values or environment.
ioActionFailure :: Value -> String
ioActionFailure value = case searchRunBlockers [value] of
    RunBlockerFound blocker -> stuckActionFailure blocker
    RunBlockerAbsent -> "Expected an IO action, but encountered a non-action value"
    RunBlockerExhausted (Just blocker) -> stuckActionFailure blocker
    RunBlockerExhausted Nothing -> "a run cannot execute a stuck IO action"

-- | formats the cause of a stuck action using only a primitive or source head name.
stuckActionFailure :: RunBlocker -> String
stuckActionFailure blocker = case blocker of
    SkippedProofField -> skippedFieldMessage
    StuckPrimitive operation -> "a run cannot execute a stuck IO action (stuck operation: prim" ++ show operation ++ ")"
    StuckVariable name -> "a run cannot execute a stuck IO action (stuck head: " ++ Text.unpack (unIdentifier name) ++ ")"
    UnknownStuck -> "a run cannot execute a stuck IO action"

-- | appends a safe blocker description to an io primitive failure.
primitiveBlockerFailure :: String -> RunBlocker -> String
primitiveBlockerFailure message blocker = case blocker of
    SkippedProofField -> skippedFieldMessage
    StuckPrimitive operation -> message ++ " (stuck operation: prim" ++ show operation ++ ")"
    StuckVariable name -> message ++ " (stuck head: " ++ Text.unpack (unIdentifier name) ++ ")"
    UnknownStuck -> message ++ " (stuck value)"

evalAbort :: Value -> Value -> Value
evalAbort ty v = VNeutral (NAbort ty (stuckNeutral v))
