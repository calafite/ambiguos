{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-11-29
-- modified: 2026-12-26

module Evaluation.Value (
    Environment,
    Closure (..),
    Value (..),
    Neutral (..),
    emptyEnvironment,
    environmentEntries,
    environmentNames,
    environmentFromList,
    environmentLookup,
    environmentUnion,
    insertVar,
    insertGlobal,
    deleteVar,
    lookupVar,
    isGlobalBinding,
    withAccessFixGlobals,
    globalReachesAccessFix,
    exprContainsAccessFix,
    branchContainsAccessFix,
    stmtContainsAccessFix,
    expressionMentions,
    branchMentions,
    stmtMentions,
    castErasureKey,
    erasingCasts,
    castsAreErased,
    withProofConstructors,
    proofConstructorArity,
    skippedFieldValue,
    skippedFieldName,
    blockedOnSkippedField,
    skippedFieldMessage,
    unwrapGlued,
) where

import AST (AccessConstant (..), AxiomConstant, BindingKey, CaseBranch (..), Clause (..), Expression (..), Guard (..), GuardedRhs (..), Identifier (..), Literal (..), PrimOp (..), PrimType (..), QuotientConstant, RecordField (..), Statement (..), UniverseLevel (..), Visibility (..), bindingKey, identifierForBindingKey, isSourceIdentifier)
import qualified Data.Map.Lazy as Map
import Data.Set (Set)
import qualified Data.Set as Set
import Substitution.FreeVariables (patternBindings, statementBindings)

data Environment = Environment (Map.Map BindingKey Value) (Map.Map Identifier Int) !(Set BindingKey) (Set BindingKey)
    deriving (Eq, Show)

-- | a closure pairs an un-evaluated expression body with its lexical environment.
data Closure = Closure
    { closureParam :: !Identifier
    , closureBody :: !Expression
    , closureEnv :: Environment
    }
    deriving (Eq, Show)

-- | semantic values in the domain of interpretation.
data Value
    = VUniverse UniverseLevel
    | VPi !Visibility !Identifier !Value !Closure
    | VLambda !Visibility !Identifier !(Maybe Value) !Closure
    | VCon !Identifier ![(Visibility, Value)]
    | VId !Value !Value !Value
    | VRefl !Value !Value
    | VVoidType
    | VPrimType !PrimType
    | VLit !Literal
    | VPrimOp !PrimOp ![Value]
    | VHole !(Maybe Identifier)
    | VMetaVar !Int
    | VPrimIdentity ![Value]
    | VPrimReflexivity ![Value]
    | VPrimJ ![Value]
    | VPrimAbort ![Value]
    | VPrimQuotient !QuotientConstant ![Value]
    | VPrimAccess !AccessConstant ![Value]
    | VPrimAccessRun ![Value]
    | VPrimAccessRec !Value !Value !Value !Value ![Value]
    | VAxiom !AxiomConstant
    | VNeutral !Neutral
    | VGlued !Neutral Value
    deriving (Eq, Show)

-- | neutral terms: computations blocked on an unknown variable or unsolved hole.
data Neutral
    = NVar !Identifier
    | NLevel !Int
    | NMetaVar !Int
    | NHole !(Maybe Identifier)
    | NApp !Neutral !Visibility !Value
    | NCase !Neutral ![CaseBranch] !Environment
    | NJ !Value !Value !Value !Value !Value !Neutral
    | NQuotLift !Value !Value !Value !Value !Value !Neutral
    | NAccessFix !Value !Value !Value !Value !Value !Value
    | NAbort !Value !Neutral
    | NStuck !Value
    | NPrimOp !PrimOp ![Value]
    | NByRun Value
    | NLocal !Identifier ![Statement] !Environment
    -- ^ a local definition that cannot be written out: its name, the definitions of its block that it needs, and the values around the block.
    deriving (Eq, Show)

-- | creates an empty lexical environment for expression evaluation.
emptyEnvironment :: Environment
emptyEnvironment = Environment Map.empty Map.empty Set.empty Set.empty

-- | returns environment bindings with their display names restored.
environmentEntries :: Environment -> [(Identifier, Value)]
environmentEntries (Environment bindings _ _ _) =
    [(identifierForBindingKey key, value) | (key, value) <- Map.toList bindings]

-- | returns the display identifiers for every typed environment key.
environmentNames :: Environment -> Set Identifier
environmentNames = Set.fromList . map fst . environmentEntries

-- | builds an environment by assigning each identifier its typed key.
environmentFromList :: [(Identifier, Value)] -> Environment
environmentFromList entries =
    Environment (Map.fromList [(bindingKey name, value) | (name, value) <- entries]) Map.empty Set.empty Set.empty

-- | looks up a typed binding without creating a neutral variable on a miss.
environmentLookup :: Identifier -> Environment -> Maybe Value
environmentLookup name (Environment bindings _ _ _) =
    Map.lookup (bindingKey name) bindings

-- | unions environments with bindings from the left side taking precedence.
environmentUnion :: Environment -> Environment -> Environment
environmentUnion (Environment left leftProofs leftGlobals leftAccessFix) (Environment right rightProofs rightGlobals rightAccessFix) =
    Environment
        (Map.union left right)
        (Map.union leftProofs rightProofs)
        (Set.union leftGlobals (Set.difference rightGlobals (Map.keysSet left)))
        (Set.union leftAccessFix (Set.difference rightAccessFix (Map.keysSet left)))

-- | inserts a local binding by local id or unresolved global spelling.
insertVar :: Identifier -> Value -> Environment -> Environment
insertVar name value (Environment bindings proofs globals accessFix) =
    Environment (Map.insert key value bindings) proofs (Set.delete key globals) accessFix
  where
    key = bindingKey name

-- | inserts a top-level global binding and marks it as global.
insertGlobal :: Identifier -> Value -> Environment -> Environment
insertGlobal name value (Environment bindings proofs globals accessFix) =
    Environment (Map.insert key value bindings) proofs (Set.insert key globals) accessFix
  where
    key = bindingKey name

-- | removes a binding by local id or unresolved global spelling.
deleteVar :: Identifier -> Environment -> Environment
deleteVar name (Environment bindings proofs globals accessFix) =
    Environment (Map.delete key bindings) proofs (Set.delete key globals) accessFix
  where
    key = bindingKey name

-- | tells whether a binding was recorded as a top-level global definition.
isGlobalBinding :: Identifier -> Environment -> Bool
isGlobalBinding name (Environment _ _ globals _) =
    Set.member (bindingKey name) globals

{- | attaches the lazily computed set of global bindings that can reach
accessibility recursion in this run environment.
-}
withAccessFixGlobals :: Set BindingKey -> Environment -> Environment
withAccessFixGlobals accessFix (Environment bindings proofs globals _) =
    Environment bindings proofs globals accessFix

{- | tells whether a live global binding in the environment can reach
accessibility recursion.
-}
globalReachesAccessFix :: Identifier -> Environment -> Bool
globalReachesAccessFix name (Environment _ _ globals accessFix) =
    let key = bindingKey name
     in Set.member key globals && Set.member key accessFix

{- | looks up a local or global variable without conflating local ids with builtins.
constructor shortcuts apply only to unresolved source names; missing ordinary
variables remain neutral so evaluation can proceed under binders.
-}
lookupVar :: Identifier -> Environment -> Value
lookupVar ident (Environment env _ _ _) =
    case ident of
        Identifier "[]" | isSourceIdentifier ident -> VCon ident []
        Identifier ":" | isSourceIdentifier ident -> VCon ident []
        _ -> case Map.lookup (bindingKey ident) env of
            Just val -> val
            Nothing -> VNeutral (NVar ident)

{- | the reserved name whose presence in an environment makes evaluation erase identity casts.
no source text can spell it, so a program cannot bind or read it.
-}
castErasureKey :: Identifier
castErasureKey = Identifier "run#erase-casts"

{- | marks an environment as the environment of a run.
a run erases identity casts as compiled code and Lean's evaluator do, while the environment of
the checker never carries the mark, so conversion keeps a cast along an assumed proof stuck.
-}
erasingCasts :: Environment -> Environment
erasingCasts = insertVar castErasureKey (VLit (LitInt 0))

-- | tells whether an environment is the environment of a run.
castsAreErased :: Environment -> Bool
castsAreErased env = maybe False (const True) (environmentLookup castErasureKey env)

{- | records the constructors of propositions that a run never reads from a proof.
each constructor is listed with its number of explicit fields. a match on such a constructor in
this environment takes its fields from the declaration and never evaluates the proof it is matched
against, so a proof that does not terminate is skipped.
-}
withProofConstructors :: Map.Map Identifier Int -> Environment -> Environment
withProofConstructors table (Environment bindings _ globals accessFix) = Environment bindings table globals accessFix

-- | the number of fields of a constructor whose proofs a run skips, or nothing for every other constructor.
proofConstructorArity :: Identifier -> Environment -> Maybe Int
proofConstructorArity name (Environment _ table _ _) = Map.lookup name table

{- | the value a run gives a field of a proof that it skips.
a field of proofs is passed on and applied like any proof, and a field of data is fixed by an index of
the proposition and has no content. both become a neutral that no computation can continue from,
so a program that reads one gets a stuck term and never invented data.
-}
skippedFieldValue :: Value
skippedFieldValue = VNeutral (NVar skippedFieldName)

-- | the name of the neutral that stands for a field of a skipped proof; no program can write it.
skippedFieldName :: Identifier
skippedFieldName = Identifier "run#skipped-field"

{- | tells whether a stuck value waits on a field of a skipped proof.
the search follows the head of a stuck term, the scrutinee of a stuck match, and the arguments of
constructors and primitives. a closure is not entered, because a closure that is never applied
cannot have been read.
-}
blockedOnSkippedField :: Value -> Bool
blockedOnSkippedField value = case value of
    VNeutral neutral -> neutralBlocked neutral
    VGlued neutral inner -> neutralBlocked neutral || blockedOnSkippedField inner
    VCon _ arguments -> any (blockedOnSkippedField . snd) arguments
    VPrimOp _ arguments -> any blockedOnSkippedField arguments
    VPrimAccessRun arguments -> any blockedOnSkippedField arguments
    VPrimAccessRec _ _ _ _ arguments -> any blockedOnSkippedField arguments
    _ -> False

-- | tells whether a stuck term waits on a field of a skipped proof, as described for values.
neutralBlocked :: Neutral -> Bool
neutralBlocked neutral = case neutral of
    NVar name -> name == skippedFieldName
    NApp function _ argument -> neutralBlocked function || blockedOnSkippedField argument
    NCase scrutinee _ _ -> neutralBlocked scrutinee
    NJ _ _ _ _ _ proof -> neutralBlocked proof
    NAccessFix a r c f x _ -> any blockedOnSkippedField [a, r, c, f, x]
    NAbort _ proof -> neutralBlocked proof
    NStuck inner -> blockedOnSkippedField inner
    NPrimOp _ arguments -> any blockedOnSkippedField arguments
    _ -> False

-- | the error of a run that has to read a field of a proof that it skipped.
skippedFieldMessage :: String
skippedFieldMessage = "a run cannot read a field of a proof: the proof is skipped at run time and the field is fixed by an index of its proposition"

{- | unwraps outer glued layers to inspect the unfolded value.
each step removes one semantic wrapper and terminates at a non-glued value.
-}
unwrapGlued :: Value -> Value
unwrapGlued (VGlued _ unfolded) = unwrapGlued unfolded
unwrapGlued val = val

-- | tells whether an expression directly mentions the accessibility recursor.
exprContainsAccessFix :: Expression -> Bool
exprContainsAccessFix expr = case expr of
    Access AccessFix -> True
    Lambda _ _ mType body ->
        maybe False exprContainsAccessFix mType || exprContainsAccessFix body
    Application _ fn arg ->
        exprContainsAccessFix fn || exprContainsAccessFix arg
    Pi _ _ dom codom ->
        exprContainsAccessFix dom || exprContainsAccessFix codom
    Let _ mType defExpr body ->
        maybe False exprContainsAccessFix mType
            || exprContainsAccessFix defExpr
            || exprContainsAccessFix body
    Case target mMotive branches ->
        exprContainsAccessFix target
            || maybe False (exprContainsAccessFix . snd) mMotive
            || any branchContainsAccessFix branches
    Annotation term ty ->
        exprContainsAccessFix term || exprContainsAccessFix ty
    ByRun inner -> exprContainsAccessFix inner
    Located _ inner -> exprContainsAccessFix inner
    Projection term _ -> exprContainsAccessFix term
    RecordLiteral _ fields -> any (exprContainsAccessFix . snd) fields
    Tuple elems -> any exprContainsAccessFix elems
    _ -> False

-- | tells whether a case branch directly mentions the accessibility recursor.
branchContainsAccessFix :: CaseBranch -> Bool
branchContainsAccessFix (CaseBranch _ rhss wheres) =
    any rhsContainsAccessFix rhss || any stmtContainsAccessFix wheres

-- | tells whether a guarded right-hand side mentions the accessibility recursor.
rhsContainsAccessFix :: GuardedRhs -> Bool
rhsContainsAccessFix (GuardedRhs guards body) =
    any guardContainsAccessFix guards || exprContainsAccessFix body

-- | tells whether a guard mentions the accessibility recursor.
guardContainsAccessFix :: Guard -> Bool
guardContainsAccessFix guard = case guard of
    BoolGuard cond -> exprContainsAccessFix cond
    PatGuard _ expr -> exprContainsAccessFix expr

-- | tells whether a statement directly mentions the accessibility recursor.
stmtContainsAccessFix :: Statement -> Bool
stmtContainsAccessFix stmt = case stmt of
    TypeSignature _ ty -> exprContainsAccessFix ty
    Definition _ _ mType expr ->
        maybe False exprContainsAccessFix mType || exprContainsAccessFix expr
    FunctionClause clause -> clauseContainsAccessFix clause
    FunctionDefinition _ _ mType clauses ->
        maybe False exprContainsAccessFix mType || any clauseContainsAccessFix clauses
    Evaluation expr -> exprContainsAccessFix expr
    DataDeclaration _ params univ constructors _ ->
        any (\(_, _, ty) -> exprContainsAccessFix ty) params
            || exprContainsAccessFix univ
            || any (exprContainsAccessFix . snd) constructors
    TypeAlias _ params body ->
        any (\(_, _, ty) -> exprContainsAccessFix ty) params || exprContainsAccessFix body
    RecordDeclaration _ params univ fields _ _ ->
        any (\(_, _, ty) -> exprContainsAccessFix ty) params
            || exprContainsAccessFix univ
            || any (exprContainsAccessFix . recordFieldType) fields
    ClassDeclaration _ supers params univ fields methods ->
        any exprContainsAccessFix supers
            || any (\(_, _, ty) -> maybe False exprContainsAccessFix ty) params
            || exprContainsAccessFix univ
            || any (exprContainsAccessFix . recordFieldType) fields
            || any (any clauseContainsAccessFix . snd) methods
    InstanceDeclaration _ params headTy methods ->
        any (\(_, _, ty) -> exprContainsAccessFix ty) params
            || exprContainsAccessFix headTy
            || any (any clauseContainsAccessFix . snd) methods
    _ -> False

-- | tells whether a function clause mentions the accessibility recursor.
clauseContainsAccessFix :: Clause -> Bool
clauseContainsAccessFix (Clause _ _ rhss wheres) =
    any rhsContainsAccessFix rhss || any stmtContainsAccessFix wheres

{- | collects every free name an expression may look up at run time, including
record field projections and record literal constructors.
-}
expressionMentions :: Expression -> Set Identifier
expressionMentions expr = case expr of
    Variable name -> Set.singleton name
    ByRun inner -> expressionMentions inner
    Located _ inner -> expressionMentions inner
    Projection term field -> Set.insert field (expressionMentions term)
    RecordLiteral name fields ->
        Set.insert
            (Identifier ("mk" <> unIdentifier name))
            (Set.insert name (Set.unions (map (expressionMentions . snd) fields)))
    Tuple elems -> Set.unions (map expressionMentions elems)
    Case target mMotive branches ->
        let targetVars = expressionMentions target
            motiveVars = maybe Set.empty (\(mv, mt) -> Set.delete mv (expressionMentions mt)) mMotive
         in Set.unions (targetVars : motiveVars : map branchMentions branches)
    Let param mType defExpr body ->
        Set.unions
            [ maybe Set.empty expressionMentions mType
            , expressionMentions defExpr
            , Set.delete param (expressionMentions body)
            ]
    Lambda _ param mType body ->
        Set.union
            (maybe Set.empty expressionMentions mType)
            (Set.delete param (expressionMentions body))
    Application _ fn arg ->
        Set.union (expressionMentions fn) (expressionMentions arg)
    Pi _ param dom codom ->
        Set.union (expressionMentions dom) (Set.delete param (expressionMentions codom))
    Annotation term ty ->
        Set.union (expressionMentions term) (expressionMentions ty)
    _ -> Set.empty

-- | collects free runtime names referenced inside a case branch.
branchMentions :: CaseBranch -> Set Identifier
branchMentions (CaseBranch pat rhss wheres) =
    let localNames = Set.fromList (concatMap statementBindings wheres)
        bodyAndWhereVars = Set.unions (map rhsMentions rhss ++ map stmtMentions wheres)
     in foldr Set.delete (Set.difference bodyAndWhereVars localNames) (patternBindings pat)

-- | collects free runtime names referenced inside a guarded right-hand side.
rhsMentions :: GuardedRhs -> Set Identifier
rhsMentions (GuardedRhs guards body) = go guards
  where
    go [] = expressionMentions body
    go (BoolGuard cond : gs) = Set.union (expressionMentions cond) (go gs)
    go (PatGuard pat gExpr : gs) =
        Set.union (expressionMentions gExpr) (foldr Set.delete (go gs) (patternBindings pat))

-- | collects free runtime names referenced inside a statement.
stmtMentions :: Statement -> Set Identifier
stmtMentions stmt = case stmt of
    TypeSignature _ ty -> expressionMentions ty
    Definition _ _ mType expr ->
        Set.union (maybe Set.empty expressionMentions mType) (expressionMentions expr)
    FunctionDefinition _ _ mType clauses ->
        Set.unions (maybe Set.empty expressionMentions mType : map clauseMentions clauses)
    FunctionClause clause -> clauseMentions clause
    Evaluation expr -> expressionMentions expr
    _ -> Set.empty

-- | collects free runtime names referenced inside a function clause.
clauseMentions :: Clause -> Set Identifier
clauseMentions (Clause _ pats rhss wheres) =
    foldr Set.delete bodyVars (concatMap patternBindings pats ++ concatMap statementBindings wheres)
  where
    bodyVars = Set.unions (map rhsMentions rhss ++ map stmtMentions wheres)
