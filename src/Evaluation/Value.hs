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
    deleteVar,
    lookupVar,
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

import AST (AccessConstant, AxiomConstant, BindingKey, CaseBranch (..), Expression (..), Identifier (..), Literal (..), PrimOp (..), PrimType (..), QuotientConstant, Statement, UniverseLevel (..), Visibility (..), bindingKey, identifierForBindingKey, isSourceIdentifier)
import qualified Data.Map.Lazy as Map
import Data.Set (Set)
import qualified Data.Set as Set

data Environment = Environment (Map.Map BindingKey Value) (Map.Map Identifier Int)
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
    | NCase !Neutral (Maybe Value) ![CaseBranch] !Environment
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
emptyEnvironment = Environment Map.empty Map.empty

-- | returns environment bindings with their display names restored.
environmentEntries :: Environment -> [(Identifier, Value)]
environmentEntries (Environment bindings _) =
    [(identifierForBindingKey key, value) | (key, value) <- Map.toList bindings]

-- | returns the display identifiers for every typed environment key.
environmentNames :: Environment -> Set Identifier
environmentNames = Set.fromList . map fst . environmentEntries

-- | builds an environment by assigning each identifier its typed key.
environmentFromList :: [(Identifier, Value)] -> Environment
environmentFromList entries =
    Environment (Map.fromList [(bindingKey name, value) | (name, value) <- entries]) Map.empty

-- | looks up a typed binding without creating a neutral variable on a miss.
environmentLookup :: Identifier -> Environment -> Maybe Value
environmentLookup name (Environment bindings _) =
    Map.lookup (bindingKey name) bindings

-- | unions environments with bindings from the left side taking precedence.
environmentUnion :: Environment -> Environment -> Environment
environmentUnion (Environment left leftProofs) (Environment right rightProofs) =
    Environment (Map.union left right) (Map.union leftProofs rightProofs)

-- | inserts a binding by local id or unresolved global spelling.
insertVar :: Identifier -> Value -> Environment -> Environment
insertVar name value (Environment bindings proofs) =
    Environment (Map.insert (bindingKey name) value bindings) proofs

-- | removes a binding by local id or unresolved global spelling.
deleteVar :: Identifier -> Environment -> Environment
deleteVar name (Environment bindings proofs) =
    Environment (Map.delete (bindingKey name) bindings) proofs

{- | looks up a local or global variable without conflating local ids with builtins.
constructor shortcuts apply only to unresolved source names; missing ordinary
variables remain neutral so evaluation can proceed under binders.
-}
lookupVar :: Identifier -> Environment -> Value
lookupVar ident (Environment env _) =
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
withProofConstructors table (Environment bindings _) = Environment bindings table

-- | the number of fields of a constructor whose proofs a run skips, or nothing for every other constructor.
proofConstructorArity :: Identifier -> Environment -> Maybe Int
proofConstructorArity name (Environment _ table) = Map.lookup name table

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
    NCase scrutinee _ _ _ -> neutralBlocked scrutinee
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
