-- | Structural invariants of 'Compiler.LCNF': SSA identifiers, scope, global
-- and constructor registration, primitive arity, case shape, join-point
-- discipline and the representations allowed before the unboxing passes.
-- Errors are collected in declaration (ascending name) order.
module Compiler.LCNF.Lint
    ( LCNFLintError (..)
    , lintLCNF
    , lintClosedLCNF
    ) where

import AST (Identifier, Literal (..))
import Compiler.LCNF
import Compiler.LIR (LPrimOp)
import Compiler.LIR.Lint (primRuntimeArity)
import Data.List (nub, (\\))
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Set (Set)
import qualified Data.Set as Set

-- | Every error names the declaration it occurs in.
data LCNFLintError
    = LCNFDuplicateVar !Identifier !VarId
    | LCNFDuplicateJoin !Identifier !JoinId
    | LCNFUnboundVar !Identifier !VarId
    | LCNFUnboundGlobal !Identifier !Identifier
    | LCNFNotADeclaration !Identifier !Identifier
    | LCNFUnknownConstructor !Identifier !CtorTag
    | LCNFConstructorTagMismatch !Identifier !CtorTag !CtorTag
    | LCNFConstructorArity !Identifier !CtorTag !Int
    | LCNFAltBinderCount !Identifier !CtorTag !Int
    | LCNFInvalidPrimitive !Identifier !LPrimOp
    | LCNFPrimitiveArity !Identifier !LPrimOp !Int !Int
    | LCNFDuplicateConstructorAlt !Identifier !CtorTag
    | LCNFDuplicateLiteralAlt !Identifier !Literal
    | LCNFMultipleDefaults !Identifier
    | LCNFDefaultNotLast !Identifier
    | LCNFUnboundJoin !Identifier !JoinId
    | LCNFJumpArity !Identifier !JoinId !Int !Int
    | LCNFUnsupportedRepresentation !Identifier !Rep
    | LCNFInvalidLetRecRhs !Identifier !VarId
    | LCNFPrematurePerceus !Identifier
    | LCNFResetCapacity !Identifier !Int
    | LCNFInvalidDictionaryArity !Identifier !Int !Int
    | LCNFUnliftedClosure !Identifier
    | LCNFDirectCallArity !Identifier !Identifier !Int !Int
    | LCNFPapArity !Identifier !Identifier !Int !Int
    deriving (Eq, Show)

data Env = Env
    { envModule :: !CModule
    , envDecl :: !Identifier
    , envVars :: !(Set VarId)
    , envJoins :: !(Map JoinId Int)
    , envReturn :: !(Maybe Rep)
    , envPerceus :: !Bool
    }

lintLCNF :: CModule -> Either [LCNFLintError] ()
lintLCNF cmodule = case lintWith False cmodule of
    [] -> Right ()
    errors -> Left errors

-- | The structural checks; reset and reuse are errors unless the module has
-- been through the reuse stage.
lintWith :: Bool -> CModule -> [LCNFLintError]
lintWith perceus cmodule = concatMap lintDeclaration (Map.elems (cmoduleDeclarations cmodule))
  where
    lintDeclaration declaration =
        let name = funName declaration
            env =
                Env
                    { envModule = cmodule
                    , envDecl = name
                    , envVars = Set.fromList (map paramId (funParams declaration))
                    , envJoins = Map.empty
                    , envReturn = Just (funRetRep declaration)
                    , envPerceus = perceus
                    }
         in ssaErrors name declaration
                ++ [LCNFInvalidDictionaryArity name (funDictArity declaration) (length (funParams declaration)) | funDictArity declaration < 0 || funDictArity declaration > length (funParams declaration)]
                ++ concatMap (checkParam name) (funParams declaration)
                ++ checkRep name (funRetRep declaration)
                ++ lintCode env (funBody declaration)

-- | 'lintLCNF' plus the post-closure-conversion requirement that no local
-- closure remains anywhere. One error per remaining closure occurrence.
lintClosedLCNF :: CModule -> Either [LCNFLintError] ()
lintClosedLCNF cmodule = case structural ++ unlifted of
    [] -> Right ()
    errors -> Left errors
  where
    structural = lintWith True cmodule
    unlifted =
        [ LCNFUnliftedClosure (funName declaration)
        | declaration <- Map.elems (cmoduleDeclarations cmodule)
        , _ <- closuresIn (funBody declaration)
        ]

-- | One entry per closure occurrence, including closures nested in closures.
closuresIn :: Code -> [()]
closuresIn code = case code of
    CLet _ value rest -> valueClosures value ++ closuresIn rest
    CLetRec bindings rest -> concatMap (valueClosures . snd) bindings ++ closuresIn rest
    CJoin _ _ rhs body -> closuresIn rhs ++ closuresIn body
    CCase _ alternatives -> concatMap alternativeClosures alternatives
    CInc _ rest -> closuresIn rest
    CDec _ rest -> closuresIn rest
    _ -> []
  where
    valueClosures value = case value of
        LValClosure _ body -> () : closuresIn body
        _ -> []
    alternativeClosures alternative = case alternative of
        AltCtor _ _ body -> closuresIn body
        AltLit _ body -> closuresIn body
        AltDefault body -> closuresIn body

duplicates :: Eq a => [a] -> [a]
duplicates items = nub (items \\ nub items)

ssaErrors :: Identifier -> FunDecl -> [LCNFLintError]
ssaErrors name declaration =
    let (vars, joins) = codeBinders (funBody declaration)
     in [LCNFDuplicateVar name v | v <- duplicates (map paramId (funParams declaration) ++ vars)]
            ++ [LCNFDuplicateJoin name j | j <- duplicates joins]

-- | Every variable and join identifier bound anywhere in the code, including
-- nested closures, in traversal order.
codeBinders :: Code -> ([VarId], [JoinId])
codeBinders code = case code of
    CLet param value rest -> combine ([paramId param], []) (valueBinders value) (codeBinders rest)
    CLetRec bindings rest ->
        foldr (\(param, value) acc -> combine ([paramId param], []) (valueBinders value) acc) (codeBinders rest) bindings
    CJoin j params rhs body -> combine (map paramId params, [j]) (codeBinders rhs) (codeBinders body)
    CCase _ alternatives -> foldr (combine ([], []) . altBinders) ([], []) alternatives
    CInc _ rest -> codeBinders rest
    CDec _ rest -> codeBinders rest
    _ -> ([], [])
  where
    combine (a, b) (c, d) (e, f) = (a ++ c ++ e, b ++ d ++ f)
    altBinders alternative = case alternative of
        AltCtor _ binders body -> let (vars, joins) = codeBinders body in (binders ++ vars, joins)
        AltLit _ body -> codeBinders body
        AltDefault body -> codeBinders body

valueBinders :: LetVal -> ([VarId], [JoinId])
valueBinders value = case value of
    LValClosure params body -> let (vars, joins) = codeBinders body in (map paramId params ++ vars, joins)
    _ -> ([], [])

checkRep :: Identifier -> Rep -> [LCNFLintError]
checkRep name rep = [LCNFUnsupportedRepresentation name rep | rep `notElem` [RBoxed, RErased]]

checkParam :: Identifier -> Param -> [LCNFLintError]
checkParam name = checkRep name . paramRep

lintCode :: Env -> Code -> [LCNFLintError]
lintCode env code = case code of
    CLet param value rest ->
        checkParam name param
            ++ lintValue env value
            ++ lintCode (bindVars [paramId param] env) rest
    CLetRec bindings rest ->
        let inner = bindVars (map (paramId . fst) bindings) env
         in concat [checkParam name param ++ letRecRhs param value ++ lintValue inner value | (param, value) <- bindings]
                ++ lintCode inner rest
    CJoin j params rhs body ->
        let recursiveEnv = env{envJoins = Map.insert j (length params) (envJoins env)}
         in concatMap (checkParam name) params
                ++ lintCode (bindVars (map paramId params) recursiveEnv) rhs
                ++ lintCode recursiveEnv body
    CJump j arguments -> jump j arguments
    CCase scrutinee alternatives ->
        variable env scrutinee ++ caseShape name alternatives ++ concatMap (lintAlternative env) alternatives
    CInc v rest -> variable env v ++ lintCode env rest
    CDec v rest -> variable env v ++ lintCode env rest
    CReturn argument -> argumentErrors env argument
    CTailCall target arguments -> declarationRef env target ++ directArity env target arguments ++ concatMap (argumentErrors env) arguments
    CUnreachable -> []
  where
    name = envDecl env
    letRecRhs param value = case value of
        LValClosure _ _ -> []
        LValArg (AGlobal _) -> []
        _ -> [LCNFInvalidLetRecRhs name (paramId param)]
    jump j arguments = case Map.lookup j (envJoins env) of
        Nothing -> [LCNFUnboundJoin name j]
        Just expected ->
            [LCNFJumpArity name j expected (length arguments) | expected /= length arguments]
                ++ concatMap (argumentErrors env) arguments
bindVars :: [VarId] -> Env -> Env
bindVars ids env = env{envVars = foldr Set.insert (envVars env) ids}

lintAlternative :: Env -> Alt -> [LCNFLintError]
lintAlternative env alternative = case alternative of
    AltCtor tag binders body ->
        constructorTag env tag
            ++ [LCNFAltBinderCount name tag (length binders) | length binders /= ctorArity tag]
            ++ lintCode (bindVars binders env) body
    AltLit _ body -> lintCode env body
    AltDefault body -> lintCode env body
  where
    name = envDecl env

caseShape :: Identifier -> [Alt] -> [LCNFLintError]
caseShape name alternatives =
    [LCNFDuplicateConstructorAlt name tag | tag <- duplicates [tag | AltCtor tag _ _ <- alternatives]]
        ++ [LCNFDuplicateLiteralAlt name literal | literal <- overlappingLiterals [literal | AltLit literal _ <- alternatives]]
        ++ defaultErrors
  where
    defaults = length [() | AltDefault _ <- alternatives]
    lastIsDefault = case reverse alternatives of
        AltDefault _ : _ -> True
        _ -> False
    defaultErrors =
        [LCNFMultipleDefaults name | defaults > 1]
            ++ [LCNFDefaultNotLast name | defaults > 0, not lastIsDefault]

lintValue :: Env -> LetVal -> [LCNFLintError]
lintValue env value = case value of
    LValArg argument -> argumentErrors env argument
    LValApp function arguments -> variable env function ++ arguments' arguments
    LValDirect target arguments -> declarationRef env target ++ directArity env target arguments ++ arguments' arguments
    LValPap target arguments -> declarationRef env target ++ papArity env target arguments ++ arguments' arguments
    LValClosure params body ->
        concatMap (checkParam name) params
            ++ lintCode (bindVars (map paramId params) env){envJoins = Map.empty, envReturn = Nothing} body
    LValCtor tag arguments -> constructorUse tag arguments
    LValProj _ source -> variable env source
    LValPrim operation arguments -> primitive operation arguments
    LValReset source capacity ->
        [LCNFPrematurePerceus name | not (envPerceus env)]
            ++ [LCNFResetCapacity name capacity | capacity < 0 || capacity > 255]
            ++ variable env source
    LValReuse token tag arguments ->
        [LCNFPrematurePerceus name | not (envPerceus env)]
            ++ [LCNFResetCapacity name (ctorArity tag) | ctorArity tag > 255]
            ++ variable env token
            ++ constructorUse tag arguments
  where
    name = envDecl env
    arguments' = concatMap (argumentErrors env)
    constructorUse tag arguments =
        constructorTag env tag
            ++ [LCNFConstructorArity name tag (length arguments) | length arguments /= ctorArity tag]
            ++ arguments' arguments
    primitive operation arguments = case primRuntimeArity operation of
        Nothing -> LCNFInvalidPrimitive name operation : arguments' arguments
        Just expected ->
            [LCNFPrimitiveArity name operation expected (length arguments) | expected /= length arguments]
                ++ arguments' arguments

variable :: Env -> VarId -> [LCNFLintError]
variable env v = [LCNFUnboundVar (envDecl env) v | Set.notMember v (envVars env)]

argumentErrors :: Env -> Arg -> [LCNFLintError]
argumentErrors env argument = case argument of
    AVar v -> variable env v
    AGlobal target
        | Map.member target (cmoduleDeclarations (envModule env)) || Map.member target (cmoduleConstructors (envModule env)) -> []
        | otherwise -> [LCNFUnboundGlobal (envDecl env) target]
    ALit _ -> []
    AErased -> []

-- | Direct calls, partial applications and tail calls must name declarations.
declarationRef :: Env -> Identifier -> [LCNFLintError]
declarationRef env target
    | Map.member target (cmoduleDeclarations (envModule env)) = []
    | Map.member target (cmoduleConstructors (envModule env)) = [LCNFNotADeclaration (envDecl env) target]
    | otherwise = [LCNFUnboundGlobal (envDecl env) target]

targetArity :: Env -> Identifier -> Maybe Int
targetArity env target = length . funParams <$> Map.lookup target (cmoduleDeclarations (envModule env))

-- | A direct or tail call supplies exactly the declaration's parameters.
directArity :: Env -> Identifier -> [Arg] -> [LCNFLintError]
directArity env target arguments = case targetArity env target of
    Just expected | expected /= length arguments -> [LCNFDirectCallArity (envDecl env) target expected (length arguments)]
    _ -> []

-- | A partial application supplies strictly fewer arguments than parameters.
papArity :: Env -> Identifier -> [Arg] -> [LCNFLintError]
papArity env target arguments = case targetArity env target of
    Just expected | length arguments >= expected -> [LCNFPapArity (envDecl env) target expected (length arguments)]
    _ -> []

constructorTag :: Env -> CtorTag -> [LCNFLintError]
constructorTag env tag = case Map.lookup (ctorName tag) (cmoduleConstructors (envModule env)) of
    Nothing -> [LCNFUnknownConstructor name tag]
    Just registered
        | registered == tag -> []
        | otherwise -> [LCNFConstructorTagMismatch name registered tag]
  where
    name = envDecl env

-- | Whether two literal patterns can match the same value. IEEE equality is
-- what the runtime uses: +0 and -0 overlap and a NaN overlaps nothing.
literalOverlaps :: Literal -> Literal -> Bool
literalOverlaps (LitFloat a) (LitFloat b) = not (isNaN a || isNaN b) && a == b
literalOverlaps a b = a == b

-- | Every literal that overlaps an earlier one, once per later occurrence.
overlappingLiterals :: [Literal] -> [Literal]
overlappingLiterals literals = [literal | (index, literal) <- zip [0 :: Int ..] literals, any (literalOverlaps literal) (take index literals)]
