module AST (
    Identifier (..),
    Visibility (..),
    Associativity (..),
    Fixity (..),
    UniverseLevel (..),
    Literal (..),
    PrimType (..),
    PrimOp (..),
    Guard (..),
    GuardedRhs (..),
    Pattern (..),
    CaseBranch (..),
    Clause (..),
    Expression (..),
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

newtype Identifier = Identifier
    { unIdentifier :: Text
    }
    deriving (Eq, Ord, Show)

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
    , fixityPrec  :: !Int
    }
    deriving (Eq, Ord, Show)

data UniverseLevel
    = UFixed !Int
    | UVar !Int
    | UMax !UniverseLevel !UniverseLevel
    | USucc !UniverseLevel
    deriving (Eq, Ord, Show)

data Literal
    = LitInt !Integer
    | LitFloat !Double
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
    = IntAdd | IntSub | IntMul | IntDiv | IntMod | IntPow | IntNeg
    | IntEq | IntNeq | IntLt | IntLe | IntGt | IntGe | BoolEq
    | IntFold
    | FloatAdd | FloatSub | FloatMul | FloatDiv | FloatNeg
    | FloatEq | FloatLt | FloatLe | FloatGt | FloatGe | FloatSqrt | FloatSin | FloatCos | FloatExp | FloatLog
    | NatToInt | IntToFloat | FloatToInt | FloatTruncate
    | CharEq | CharToInt | IntToChar
    | StringAppend | StringLength | StringEq | StringIndex | StringSlice
    | StringToList | ListToString
    | ArrayNew | ArrayLength | ArrayGet | ArraySet
    | IntToString | FloatToString | CharToString
    | IOPure | IOBind | IOPutStr | IOPutStrLn | IOGetLine | IOReadFile | IOWriteFile
    deriving (Eq, Ord, Show)

-- | Guard for pattern matching: boolean condition or pattern guard.
data Guard
    = BoolGuard !Expression
    | PatGuard !Pattern !Expression
    deriving (Eq, Show)

-- | A right-hand side with its guards.
data GuardedRhs = GuardedRhs
    { guardedRhsGuards :: ![Guard]
    , guardedRhsBody   :: !Expression
    }
    deriving (Eq, Show)

-- | Pattern: variables, constructors, literals, as-patterns, lists, tuples.
data Pattern
    = PatVar !Identifier
    | PatWild
    | PatAs !Identifier !Pattern
    | PatLit !Literal
    | PatCon !Identifier ![Pattern]
    | PatTuple ![Pattern]
    | PatList ![Pattern]
    deriving (Eq, Show)

-- | A case branch with optional guards and where bindings.
data CaseBranch = CaseBranch
    { branchPattern :: !Pattern
    , branchRhss    :: ![GuardedRhs]
    , branchWhere   :: ![Statement]
    }
    deriving (Eq, Show)

-- | Record field declaration.
data RecordField = RecordField
    { recordFieldName :: !Identifier
    , recordFieldType :: !Expression
    }
    deriving (Eq, Show)

-- | Record information stored in the context.
data RecordInfo = RecordInfo
    { recordName      :: !Identifier
    , recordParams    :: ![(Visibility, Identifier, Expression)]
    , recordUniverse  :: !Expression
    , recordFields    :: ![RecordField]
    , recordConName   :: !Identifier
    }
    deriving (Eq, Show)

-- | Expressions in the core language.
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

-- | The variable a record update binds the updated record to. The parser
-- reads @e { f = v }@ as @let record# = e in record# { f = v }@, so @e@ is
-- evaluated once and stays an ordinary subterm; the name cannot be written in
-- source code, so it never captures or shadows a user's variable.
recordUpdateBinder :: Identifier
recordUpdateBinder = Identifier (Text.pack "record#")

-- | The internal name of the field function of a record: @R#f@ for field
-- @f@ of record @R@. A projection @e.f@ elaborates to it, found through the
-- type of @e@ rather than the scope, so that a local variable named @f@ does
-- not capture the field. The name cannot be written in source code.
fieldFunctionName :: Identifier -> Identifier -> Identifier
fieldFunctionName (Identifier record) (Identifier field) = Identifier (record <> Text.pack "#" <> field)

-- | The field a 'fieldFunctionName' projects, if the name is one.
fieldOfFieldFunction :: Identifier -> Maybe Identifier
fieldOfFieldFunction (Identifier name) =
    let (record, rest) = Text.breakOn (Text.pack "#") name
     in case Text.uncons rest of
            Just (_, field)
                | not (Text.null record) && not (Text.null field) && not (Text.isInfixOf (Text.pack "#") field) ->
                    Just (Identifier field)
            _ -> Nothing

-- | Whether a name is internal to the implementation (such as
-- 'recordUpdateBinder' or a 'fieldFunctionName'): no source code can name it.
isInternalName :: Identifier -> Bool
isInternalName (Identifier name) = Text.isInfixOf (Text.pack "#") name

-- | A clause: name, patterns, guarded right-hand sides, optional where bindings.
data Clause = Clause
    { clauseName   :: !Identifier
    , clausePats   :: ![Pattern]
    , clauseRhss   :: ![GuardedRhs]
    , clauseWhere  :: ![Statement]
    }
    deriving (Eq, Show)

data ImportSpec
    = ImportSelective ![Identifier]
    | ImportHiding ![Identifier]
    deriving (Eq, Show)

-- | Top-level statements. The trailing @[Identifier]@ of a data or record
-- declaration lists the classes of its @deriving@ clause.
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
