{-# LANGUAGE PatternSynonyms #-}

{-
author: Walter Linhares
created: 2026-10-31
modified: 2026-12-26
-}

module AST (
    Identifier (Identifier, identifierLocalId, unIdentifier),
    BindingKey (..),
    LocalId (..),
    bindingKey,
    identifierForBindingKey,
    isSourceIdentifier,
    localIdentifier,
    Visibility (..),
    Associativity (..),
    Fixity (..),
    UniverseLevel (.., PropLevel, TypeLevel),
    typeLevelAt,
    propRank,
    typeRank,
    Literal (..),
    PrimType (..),
    PrimOp (..),
    Guard (..),
    GuardedRhs (..),
    Pattern (..),
    explicitPatterns,
    hiddenPatternNames,
    CaseBranch (..),
    Clause (..),
    Expression (..),
    AccessConstant (..),
    accessConstants,
    accessArity,
    accessName,
    QuotientConstant (..),
    AxiomConstant (..),
    axiomName,
    axiomConstants,
    quotientArity,
    quotientName,
    quotientConstants,
    RecordField (..),
    RecordInfo (..),
    ImportSpec (..),
    Statement (..),
    recordUpdateBinder,
    fieldFunctionName,
    fieldOfFieldFunction,
    isInternalName,
) where

import Data.Text (Text)
import qualified Data.Text as Text
import Diagnostics (SourceSpan (..))
import FloatLiteral (FloatLiteral)

newtype LocalId = LocalId Integer
    deriving (Eq, Ord, Show)

data Identifier = IdentifierData
    { unIdentifier :: !Text
    , identifierLocalId :: !(Maybe LocalId)
    }

data BindingKey
    = GlobalBinding !Text
    | LocalBinding !LocalId !Text
    deriving (Show)

instance Eq BindingKey where
    GlobalBinding left == GlobalBinding right = left == right
    LocalBinding left _ == LocalBinding right _ = left == right
    _ == _ = False

instance Ord BindingKey where
    compare (GlobalBinding left) (GlobalBinding right) = compare left right
    compare (GlobalBinding _) (LocalBinding _ _) = LT
    compare (LocalBinding _ _) (GlobalBinding _) = GT
    compare (LocalBinding left _) (LocalBinding right _) = compare left right

pattern Identifier :: Text -> Identifier
pattern Identifier name <- IdentifierData name _
  where
    Identifier name = IdentifierData name Nothing

{-# COMPLETE Identifier #-}

instance Eq Identifier where
    IdentifierData leftName Nothing == IdentifierData rightName Nothing = leftName == rightName
    IdentifierData _ (Just leftId) == IdentifierData _ (Just rightId) = leftId == rightId
    _ == _ = False

instance Ord Identifier where
    compare (IdentifierData leftName leftId) (IdentifierData rightName rightId) =
        compare (leftId, identityValue leftName leftId) (rightId, identityValue rightName rightId)
      where
        identityValue name Nothing = Left name
        identityValue _ (Just localId) = Right localId

instance Show Identifier where
    showsPrec precedence identifier =
        case identifierLocalId identifier of
            Nothing -> showParen (precedence > 10) (showString "Identifier " . shows (unIdentifier identifier))
            Just localId -> showParen (precedence > 10) (showString "LocalIdentifier " . shows localId . showChar ' ' . shows (unIdentifier identifier))

-- | creates a resolved local name while keeping its source spelling for display.
localIdentifier :: LocalId -> Identifier -> Identifier
localIdentifier localId identifier = IdentifierData (unIdentifier identifier) (Just localId)

-- | extracts a typed key without using a local spelling as its identity.
bindingKey :: Identifier -> BindingKey
bindingKey identifier = case identifierLocalId identifier of
    Just localId -> LocalBinding localId (unIdentifier identifier)
    Nothing -> GlobalBinding (unIdentifier identifier)

-- | restores the display name and identity carried by a typed key.
identifierForBindingKey :: BindingKey -> Identifier
identifierForBindingKey key = case key of
    GlobalBinding name -> Identifier name
    LocalBinding localId name -> localIdentifier localId (Identifier name)

-- | identifies a source spelling that has not been resolved to a local binder.
isSourceIdentifier :: Identifier -> Bool
isSourceIdentifier identifier = case identifierLocalId identifier of
    Nothing -> True
    Just _ -> False

data Visibility
    = Explicit
    | Implicit
    | Instance
    deriving (Eq, Ord, Show)

data Associativity
    = AssocLeft
    | AssocRight
    | AssocNone
    deriving (Eq, Ord, Show)

data Fixity = Fixity
    { fixityAssoc :: !Associativity
    , fixityPrec :: !Int
    }
    deriving (Eq, Ord, Show)

-- | a universe level as a number, counted as Lean does: the sort of
-- propositions is level zero, the lowest type universe is level one, and the
-- universe written with the numeral n is level n plus one. use the named
-- patterns and helpers below rather than a bare number.
data UniverseLevel
    = UFixed !Int
    | UVar !Int
    | UMax !UniverseLevel !UniverseLevel
    | USucc !UniverseLevel
    deriving (Eq, Ord, Show)

-- | the sort of propositions, below every type universe.
pattern PropLevel :: UniverseLevel
pattern PropLevel = UFixed 0

-- | the lowest type universe, written with no numeral or with the numeral zero.
pattern TypeLevel :: UniverseLevel
pattern TypeLevel = UFixed 1

-- | the level of the universe a user writes with the numeral n, so that the
-- numeral zero names the lowest type universe.
typeLevelAt :: Int -> UniverseLevel
typeLevelAt numeral = UFixed (typeRank + numeral)

-- | the numeric rank of the sort of propositions.
propRank :: Int
propRank = 0

-- | the numeric rank of the lowest type universe.
typeRank :: Int
typeRank = 1

data Literal
    = LitInt !Integer
    | LitFloat !FloatLiteral
    | LitChar !Char
    | LitString !Text
    deriving (Eq, Show)

data PrimType
    = PTInt
    | PTFloat
    | PTChar
    | PTIO
    | PTArray
    deriving (Eq, Ord, Show)

data PrimOp
    = IntAdd
    | IntSub
    | IntMul
    | IntDiv
    | IntMod
    | IntPow
    | IntNeg
    | IntEq
    | IntNeq
    | IntLt
    | IntLe
    | IntGt
    | IntGe
    | BoolEq
    | IntFold
    | FloatAdd
    | FloatSub
    | FloatMul
    | FloatDiv
    | FloatNeg
    | FloatEq
    | FloatLt
    | FloatLe
    | FloatGt
    | FloatGe
    | FloatSqrt
    | FloatSin
    | FloatCos
    | FloatExp
    | FloatLog
    | NatToInt
    | IntToFloat
    | FloatToInt
    | FloatTruncate
    | CharEq
    | CharToInt
    | IntToChar
    | StringAppend
    | StringLength
    | StringEq
    | StringIndex
    | StringSlice
    | StringToList
    | ListToString
    | ArrayNew
    | ArrayLength
    | ArrayGet
    | ArraySet
    | IntToString
    | FloatToString
    | CharToString
    | IOPure
    | IOBind
    | IOPutStr
    | IOPutStrLn
    | IOGetLine
    | IOReadFile
    | IOWriteFile
    deriving (Eq, Ord, Show)

-- | guard for pattern matching: boolean condition or pattern guard.
data Guard
    = BoolGuard !Expression
    | PatGuard !Pattern !Expression
    deriving (Eq, Show)

-- | a right-hand side with its guards.
data GuardedRhs = GuardedRhs
    { guardedRhsGuards :: ![Guard]
    , guardedRhsBody :: !Expression
    }
    deriving (Eq, Show)

-- | pattern: variables, constructors, literals, as-patterns, lists, tuples.
data Pattern
    = PatVar !Identifier
    | PatWild
    | PatAs !Identifier !Pattern
    | PatLit !Literal
    | PatCon !Identifier ![Pattern]
    | PatTuple ![Pattern]
    | PatList ![Pattern]
    | -- | the name of a hidden field. only the checker writes it, among the arguments of a constructor,
      -- since no program can name such a field in a pattern.
      PatHidden !Identifier
    deriving (Eq, Show)

-- | the arguments of a constructor pattern that a program writes.
explicitPatterns :: [Pattern] -> [Pattern]
explicitPatterns arguments = [argument | argument <- arguments, isWritten argument]
  where
    isWritten argument = case argument of
        PatHidden _ -> False
        _ -> True

{- | the names of the hidden fields among the arguments of a constructor pattern, in their order.
the parameters of the datatype are not among them: the type of the matched value fixes those.
-}
hiddenPatternNames :: [Pattern] -> [Identifier]
hiddenPatternNames arguments = [name | PatHidden name <- arguments]

-- | a case branch with optional guards and where bindings.
data CaseBranch = CaseBranch
    { branchPattern :: !Pattern
    , branchRhss :: ![GuardedRhs]
    , branchWhere :: ![Statement]
    }
    deriving (Eq, Show)

-- | record field declaration.
data RecordField = RecordField
    { recordFieldName :: !Identifier
    , recordFieldType :: !Expression
    }
    deriving (Eq, Show)

-- | record information stored in the context.
data RecordInfo = RecordInfo
    { recordName :: !Identifier
    , recordParams :: ![(Visibility, Identifier, Expression)]
    , recordUniverse :: !Expression
    , recordFields :: ![RecordField]
    , recordConName :: !Identifier
    }
    deriving (Eq, Show)

-- | expressions in the core language.
data Expression
    = Variable Identifier
    | Universe UniverseLevel
    | Lambda Visibility Identifier (Maybe Expression) Expression
    | Application Visibility Expression Expression
    | Pi Visibility Identifier Expression Expression
    | Let Identifier (Maybe Expression) Expression Expression
    | Case Expression (Maybe (Identifier, Expression)) [CaseBranch]
    | Literal !Literal
    | PrimType !PrimType
    | PrimOp !PrimOp
    | Annotation Expression Expression
    | Identity
    | Reflexivity
    | J
    | Quotient !QuotientConstant
    | Axiom !AxiomConstant
    | Access !AccessConstant
    | VoidType
    | Abort
    | ByRun Expression
    | Hole (Maybe Identifier)
    | MetaVar Int
    | Located !SourceSpan !Expression
    | Projection !Expression !Identifier
    | RecordLiteral !Identifier ![(Identifier, Expression)]
    | Tuple ![Expression]
    deriving (Eq, Show)

{- | the axioms of the kernel that are neither definitions nor data.

an axiom is a constant with a type and no value: no rule computes with it, so
a term built from one is stuck, and its only use is as a proof. propext is the
one axiom for now: two propositions that imply each other are equal.
-}
data AxiomConstant
    = AxiomPropext
    deriving (Eq, Ord, Show, Enum, Bounded)

-- | every axiom constant, in the order of the declaration.
axiomConstants :: [AxiomConstant]
axiomConstants = [minBound .. maxBound]

-- | the name an axiom constant is written with in source text.
axiomName :: AxiomConstant -> Text
axiomName constant = case constant of
    AxiomPropext -> Text.pack "propext"

{- | the two constants for accessibility recursion and its unfolding equation.

accessibility recursion eliminates an accessibility proof into any type in the
lowest universe, and its equation states the one-step unfolding of that
recursor.
-}
data AccessConstant
    = AccessFix
    | AccessFixEq
    deriving (Eq, Ord, Show, Enum, Bounded)

-- | every accessibility constant, in the order of the declaration.
accessConstants :: [AccessConstant]
accessConstants = [minBound .. maxBound]

-- | how many explicit arguments an accessibility constant takes before it
-- stands for its result.
accessArity :: AccessConstant -> Int
accessArity constant = case constant of
    AccessFix -> 6
    AccessFixEq -> 7

-- | the name an accessibility constant is written with in source text.
accessName :: AccessConstant -> Text
accessName constant = case constant of
    AccessFix -> Text.pack "Acc.fix"
    AccessFixEq -> Text.pack "Acc.fixEq"

{- | the five constants that make up quotient types.

the type former, the constructor of a class, the eliminator into any type,
the eliminator into a proposition and the axiom that identifies related
elements. each one is written with the fixed name of its spelling and takes the
type it ranges over as its first explicit argument.
-}
data QuotientConstant
    = QuotientType
    | QuotientMake
    | QuotientLift
    | QuotientInduction
    | QuotientSound
    deriving (Eq, Ord, Show, Enum, Bounded)

-- | every quotient constant, in the order of the declaration.
quotientConstants :: [QuotientConstant]
quotientConstants = [minBound .. maxBound]

{- | how many explicit arguments a quotient constant takes before it stands for
its result: the type former takes the carrier and the relation, a class takes
those and an element, a lift takes the carrier, the relation, the target, the
function, the respect proof and the class, an induction takes the carrier, the
relation, the motive, the case for elements and the class, and soundness takes
the carrier, the relation, two elements and the proof that they are related.
-}
quotientArity :: QuotientConstant -> Int
quotientArity constant = case constant of
    QuotientType -> 2
    QuotientMake -> 3
    QuotientLift -> 6
    QuotientInduction -> 5
    QuotientSound -> 5

-- | the name a quotient constant is written with in source text.
quotientName :: QuotientConstant -> Text
quotientName constant = case constant of
    QuotientType -> Text.pack "Quot"
    QuotientMake -> Text.pack "Quot.mk"
    QuotientLift -> Text.pack "Quot.lift"
    QuotientInduction -> Text.pack "Quot.ind"
    QuotientSound -> Text.pack "Quot.sound"

{- | creates an internal binder for record updates.
the parser uses it to evaluate the updated value once without source capture.
-}
recordUpdateBinder :: Identifier
recordUpdateBinder = Identifier (Text.pack "record#")

{- | constructs an internal field-function name for a record projection.
the record type selects the field function, so local spellings cannot capture it.
-}
fieldFunctionName :: Identifier -> Identifier -> Identifier
fieldFunctionName (Identifier record) (Identifier field) = Identifier (record <> Text.pack "#" <> field)

-- | extracts a field label from an internal field-function name, if recognized.
fieldOfFieldFunction :: Identifier -> Maybe Identifier
fieldOfFieldFunction (Identifier name) =
    let (record, rest) = Text.breakOn (Text.pack "#") name
     in case Text.uncons rest of
            Just (_, field)
                | not (Text.null record) && not (Text.null field) && not (Text.isInfixOf (Text.pack "#") field) ->
                    Just (Identifier field)
            _ -> Nothing

-- | recognizes implementation-generated names unavailable to source code.
isInternalName :: Identifier -> Bool
isInternalName (Identifier name) = Text.isInfixOf (Text.pack "#") name

-- | a clause: name, patterns, guarded right-hand sides, optional where bindings.
data Clause = Clause
    { clauseName :: !Identifier
    , clausePats :: ![Pattern]
    , clauseRhss :: ![GuardedRhs]
    , clauseWhere :: ![Statement]
    }
    deriving (Eq, Show)

data ImportSpec
    = ImportSelective ![Identifier]
    | ImportHiding ![Identifier]
    deriving (Eq, Show)

{- | represents top-level declarations and evaluation statements.
data and record declarations retain the classes requested by deriving clauses.
-}
data Statement
    = TypeSignature !Identifier !Expression
    | Definition !Bool Identifier (Maybe Expression) Expression
    | FunctionClause !Clause
    | FunctionDefinition !Bool !Identifier !(Maybe Expression) ![Clause]
    | Evaluation Expression
    | DataDeclaration Identifier [(Visibility, Identifier, Expression)] Expression [(Identifier, Expression)] [Identifier]
    | TypeAlias Identifier [(Visibility, Identifier, Expression)] Expression
    | FixityDeclaration !Associativity !Int ![Identifier]
    | RecordDeclaration Identifier [(Visibility, Identifier, Expression)] Expression [RecordField] (Maybe Identifier) [Identifier]
    | ModuleHeader [Identifier]
    | ImportStmt !Bool ![Identifier] !(Maybe ImportSpec) !(Maybe Identifier)
    | ClassDeclaration Identifier [Expression] [(Visibility, Identifier, Maybe Expression)] Expression [RecordField] [(Identifier, [Clause])]
    | InstanceDeclaration Identifier [(Visibility, Identifier, Expression)] Expression [(Identifier, [Clause])]
    deriving (Eq, Show)
