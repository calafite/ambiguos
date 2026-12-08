{-# LANGUAGE OverloadedStrings #-}

-- | Deterministic textual rendering of 'Compiler.LIR' modules. The output is
-- meant for reading and snapshot tests; it is not parsed back.
module Compiler.LIR.Pretty
    ( renderLModule
    ) where

import AST (Identifier (..), Literal (..), PrimOp)
import Compiler.LIR
    ( LAlt (..)
    , LConTag (..)
    , LDecl (..)
    , LExpr (..)
    , LModule (..)
    , LPrimOp (..)
    , LVar (..)
    )
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import qualified Data.Text as Text

renderLModule :: LModule -> Text
renderLModule lmodule =
    Text.unlines
        ( ["constructors:"]
            ++ [indent 1 ("con " <> unIdentifier name <> " " <> tagText tag) | (name, tag) <- Map.toAscList (lmoduleConstructors lmodule)]
            ++ [""]
            ++ concat
                [ ["decl " <> unIdentifier name <> " [dicts=" <> number (ldeclDictArity declaration) <> "] ="] ++ map (indent 1) (block (ldeclBody declaration)) ++ [""]
                | (name, declaration) <- Map.toAscList (lmoduleDeclarations lmodule)
                ]
        )

indent :: Int -> Text -> Text
indent levels line = Text.replicate (2 * levels) " " <> line

tagText :: LConTag -> Text
tagText tag = "tag=" <> number (conTagIndex tag) <> " arity=" <> number (conArity tag)

constructorText :: LConTag -> Text
constructorText tag = unIdentifier (conName tag) <> "#" <> number (conTagIndex tag) <> "/" <> number (conArity tag)

number :: Show a => a -> Text
number = Text.pack . show

variable :: LVar -> Text
variable (LVar index) = "%" <> number index

literal :: Literal -> Text
literal value = case value of
    LitInt n -> number n
    LitFloat d -> number d
    LitChar c -> number c
    LitString s -> number (Text.unpack s)

primitive :: LPrimOp -> Text
primitive operation = case operation of
    LPrimPure op -> "prim " <> operationName op
    LPrimIO op -> "io " <> operationName op

operationName :: PrimOp -> Text
operationName = number

-- | A single-line rendering, when the expression is simple enough.
inline :: LExpr -> Maybe Text
inline expression = case expression of
    LVarRef v -> Just (variable v)
    LGlobal name -> Just ("@" <> unIdentifier name)
    LLit value -> Just (literal value)
    LUnitErased -> Just "erased"
    LUnreachable -> Just "unreachable"
    LCon tag [] -> Just ("(con " <> constructorText tag <> ")")
    LCon tag arguments -> compound ("con " <> constructorText tag) arguments
    LApp {} ->
        let (function, arguments) = spine expression []
         in compound "apply" (function : arguments)
    LPrim operation arguments -> compound (primitive operation) arguments
    _ -> Nothing
  where
    compound label parts = do
        rendered <- mapM inline parts
        Just ("(" <> Text.unwords (label : rendered) <> ")")

spine :: LExpr -> [LExpr] -> (LExpr, [LExpr])
spine expression arguments = case expression of
    LApp function argument -> spine function (argument : arguments)
    _ -> (expression, arguments)

block :: LExpr -> [Text]
block expression = case inline expression of
    Just text -> [text]
    Nothing -> case expression of
        LLam {} ->
            let (parameters, body) = lambdas expression
             in ["\\" <> Text.unwords (map variable parameters) <> " ->"] ++ map (indent 1) (block body)
        LApp {} ->
            let (function, arguments) = spine expression []
             in "apply" : concatMap (map (indent 1) . block) (function : arguments)
        LCon tag arguments -> ("con " <> constructorText tag) : concatMap (map (indent 1) . block) arguments
        LPrim operation arguments -> primitive operation : concatMap (map (indent 1) . block) arguments
        LLet v value body ->
            ["let " <> variable v <> " ="] ++ map (indent 1) (block value) ++ ["in"] ++ block body
        LLetRec bindings body ->
            ["letrec"]
                ++ concat [map (indent 1) ((variable v <> " =") : map (indent 1) (block rhs)) | (v, rhs) <- bindings]
                ++ ["in"]
                ++ block body
        LCase scrutinee alternatives ->
            ( case inline scrutinee of
                Just text -> ["case " <> text <> " of"]
                Nothing -> ["case"] ++ map (indent 1) (block scrutinee) ++ ["of"]
            )
                ++ concatMap (map (indent 1) . alternative) alternatives
        _ -> []

lambdas :: LExpr -> ([LVar], LExpr)
lambdas expression = case expression of
    LLam v body -> let (more, inner) = lambdas body in (v : more, inner)
    _ -> ([], expression)

alternative :: LAlt -> [Text]
alternative alt = case alt of
    LAltCon tag binders body -> arm (Text.unwords (constructorText tag : map variable binders)) body
    LAltLit value body -> arm (literal value) body
    LAltDefault body -> arm "_" body
  where
    arm header body = (header <> " ->") : map (indent 1) (block body)
