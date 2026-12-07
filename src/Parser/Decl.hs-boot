module Parser.Decl
    ( parseOptionalWhere
    ) where

import AST (Statement)
import Parser.Monad (FixityEnv, Parser)

-- | Declared here so that "Parser.Expr" can read the @where@ block of a case
-- branch: declarations and expressions are mutually recursive.
parseOptionalWhere :: FixityEnv -> Parser [Statement]
