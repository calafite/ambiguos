-- author: Walter Linhares
-- created: 2026-12-24
-- modified: 2026-12-24

-- | what the termination check tells the user about a recursive call that it cannot justify.
module TypeChecker.RecursionFailure (
    RecursionFailure (..),
    RejectedArgument (..),
    SizeFailure (..),
) where

import AST (Expression, Identifier)

-- | a recursive call without a decrease: the definition it calls and the arguments that are not smaller.
data RecursionFailure = RecursionFailure
    { failureCallee :: !Identifier
    , failureArguments :: ![RejectedArgument]
    }
    deriving (Eq, Show)

-- | an explicit argument of a recursive call that is not smaller, its position counted from one, and the reason.
data RejectedArgument = RejectedArgument
    { rejectedPosition :: !Int
    , rejectedArgument :: !Expression
    , rejectedReason :: !SizeFailure
    }
    deriving (Eq, Show)

-- | why an argument does not count as smaller.
data SizeFailure
    = -- | the declared type of the parameter is neither a datatype nor the integers.
      TypeWithoutSize !Expression
    | -- | the argument was found in a field of this constructor whose declared type is not the datatype itself.
      FieldWithoutSize !Identifier
    | -- | the argument can be as large as the explicit parameter of the caller at this position, counted from one.
      SameSize !Int
    | -- | nothing relates the argument to a parameter.
      UnknownSize
    deriving (Eq, Show)
