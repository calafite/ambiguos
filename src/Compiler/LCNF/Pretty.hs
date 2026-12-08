{-# LANGUAGE OverloadedStrings #-}

-- | Deterministic textual rendering of 'Compiler.LCNF' modules, for reading
-- and snapshot tests. The output is not parsed back.
module Compiler.LCNF.Pretty
    ( renderCModule
    ) where

import AST (Identifier (..), Literal (..))
import Compiler.LCNF
import Compiler.LIR (LPrimOp (..))
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import qualified Data.Text as Text

renderCModule :: CModule -> Text
renderCModule cmodule =
    Text.unlines
        ( ["constructors:"]
            ++ [indent 1 ("con " <> unIdentifier name <> " " <> tagDetails tag) | (name, tag) <- Map.toAscList (cmoduleConstructors cmodule)]
            ++ [""]
            ++ concat
                [ declarationLines declaration ++ [""]
                | declaration <- Map.elems (cmoduleDeclarations cmodule)
                ]
        )

declarationLines :: FunDecl -> [Text]
declarationLines declaration =
    [ "fun "
        <> unIdentifier (funName declaration)
        <> "("
        <> Text.intercalate ", " (map paramText (funParams declaration))
        <> ") -> "
        <> repText (funRetRep declaration)
        <> " ["
        <> Text.unwords
            ( ["global" | funIsGlobal declaration]
                ++ ["inline=" <> number (funInline declaration), "dicts=" <> number (funDictArity declaration)]
            )
        <> "] ="
    ]
        ++ map (indent 1) (codeLines (funBody declaration))

indent :: Int -> Text -> Text
indent levels line = Text.replicate (2 * levels) " " <> line

number :: Show a => a -> Text
number = Text.pack . show

varText :: VarId -> Text
varText (VarId n) = "%" <> number n

joinText :: JoinId -> Text
joinText (JoinId n) = "j" <> number n

repText :: Rep -> Text
repText rep = case rep of
    RBoxed -> "boxed"
    RI64 -> "i64"
    RF64 -> "f64"
    RChar -> "char"
    RErased -> "erased"

paramText :: Param -> Text
paramText param =
    varText (paramId param) <> ":" <> repText (paramRep param) <> (if paramBorrowed param then " borrowed" else "")

literalText :: Literal -> Text
literalText value = case value of
    LitInt n -> number n
    LitFloat d -> number d
    LitChar c -> number c
    LitString s -> number (Text.unpack s)

argText :: Arg -> Text
argText argument = case argument of
    AVar v -> varText v
    AGlobal name -> "@" <> unIdentifier name
    ALit value -> literalText value
    AErased -> "erased"

argsText :: [Arg] -> Text
argsText arguments = "(" <> Text.intercalate ", " (map argText arguments) <> ")"

tagText :: CtorTag -> Text
tagText tag = unIdentifier (ctorName tag) <> "#" <> number (ctorIndex tag) <> "/" <> number (ctorArity tag)

tagDetails :: CtorTag -> Text
tagDetails tag = "tag=" <> number (ctorIndex tag) <> " arity=" <> number (ctorArity tag) <> " enum=" <> (if ctorIsEnum tag then "true" else "false")

primitiveText :: LPrimOp -> Text
primitiveText operation = case operation of
    LPrimPure op -> "prim " <> number op
    LPrimIO op -> "io " <> number op

-- | A binding's right-hand side; closures span several lines.
bindingLines :: Text -> LetVal -> [Text]
bindingLines header value = case value of
    LValClosure params body ->
        [header <> "closure (" <> Text.intercalate ", " (map paramText params) <> ") {"]
            ++ map (indent 1) (codeLines body)
            ++ ["}"]
    _ -> [header <> simpleValue value]

simpleValue :: LetVal -> Text
simpleValue value = case value of
    LValArg argument -> argText argument
    LValApp function arguments -> "apply " <> varText function <> argsText arguments
    LValDirect target arguments -> "call @" <> unIdentifier target <> argsText arguments
    LValPap target arguments -> "pap @" <> unIdentifier target <> argsText arguments
    LValClosure _ _ -> "closure"
    LValCtor tag arguments -> "ctor " <> tagText tag <> argsText arguments
    LValProj index source -> "proj " <> number index <> " " <> varText source
    LValPrim operation arguments -> primitiveText operation <> argsText arguments
    LValReset source capacity -> "reset " <> varText source <> " min=" <> number capacity
    LValReuse token tag arguments -> "reuse " <> varText token <> " " <> tagText tag <> argsText arguments

codeLines :: Code -> [Text]
codeLines code = case code of
    CLet param value rest -> bindingLines ("let " <> paramText param <> " = ") value ++ codeLines rest
    CLetRec bindings rest ->
        concat
            [ bindingLines ((if position == (0 :: Int) then "letrec " else "and ") <> paramText param <> " = ") value
            | (position, (param, value)) <- zip [0 ..] bindings
            ]
            ++ codeLines rest
    CJoin join params rhs body ->
        ["join " <> joinText join <> "(" <> Text.intercalate ", " (map paramText params) <> ") = {"]
            ++ map (indent 1) (codeLines rhs)
            ++ ["}"]
            ++ codeLines body
    CJump join arguments -> ["jump " <> joinText join <> argsText arguments]
    CCase scrutinee alternatives ->
        ["case " <> varText scrutinee <> " of"] ++ concatMap (map (indent 1) . alternativeLines) alternatives
    CInc v rest -> ("inc " <> varText v) : codeLines rest
    CDec v rest -> ("dec " <> varText v) : codeLines rest
    CReturn argument -> ["return " <> argText argument]
    CTailCall target arguments -> ["tailcall @" <> unIdentifier target <> argsText arguments]
    CUnreachable -> ["unreachable"]

alternativeLines :: Alt -> [Text]
alternativeLines alternative = case alternative of
    AltCtor tag binders body -> arm (Text.unwords (tagText tag : map varText binders)) body
    AltLit value body -> arm (literalText value) body
    AltDefault body -> arm "_" body
  where
    arm header body = (header <> " ->") : map (indent 1) (codeLines body)
