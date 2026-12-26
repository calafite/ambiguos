{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-09
-- modified: 2026-12-25

-- | Bounded static scalar-argument worker specialization. A saturated direct or
-- tail call that passes an Int, Float or Char literal after the dictionary
-- prefix is redirected to a worker that is a copy of the target without those
-- parameters; the removed parameters are bound to the literals at the top of
-- the worker, so the simplifier can fold with them. Workers keep the boxed
-- representation: this is not raw unboxing. The original entry point and
-- signature remain available for partial applications and unknown callers (its
-- body may itself contain direct calls redirected to other workers). Calls are
-- keyed by exact literal identity (floats by their IEEE bits). Generated workers
-- carry the reserved marker @$ww@ in their name and are never specialized again.
module Compiler.LCNF.WorkerWrapper
    ( WorkerWrapperError (..)
    , WorkerWrapperStats (..)
    , workerWrapperLCNF
    ) where

import AST (Identifier (..), Literal (..))
import Compiler.LCNF
import Compiler.LCNF.Inline (codeSize)
import Compiler.LCNF.Lint (LCNFLintError, lintClosedLCNF)
import Control.Monad (guard)
import qualified Data.Map.Strict as Map
import Data.Map.Strict (Map)
import Data.Maybe (isJust)
import qualified Data.Set as Set
import Data.Set (Set)
import Data.Text (Text)
import qualified Data.Text as Text
import Data.Word (Word64)
import FloatLiteral (floatBits, floatFromBits)

data WorkerWrapperError
    = WorkerWrapperInvalidInput ![LCNFLintError]
    | WorkerWrapperInvalidOutput ![LCNFLintError]
    deriving (Eq, Show)

data WorkerWrapperStats = WorkerWrapperStats
    { workerCandidates :: !Int
    , workerClones :: !Int
    , workerRewrittenSites :: !Int
    , workerSkippedCandidates :: !Int
    }
    deriving (Eq, Show)

instance Semigroup WorkerWrapperStats where
    WorkerWrapperStats a b c d <> WorkerWrapperStats a' b' c' d' = WorkerWrapperStats (a + a') (b + b') (c + c') (d + d')

instance Monoid WorkerWrapperStats where
    mempty = WorkerWrapperStats 0 0 0 0

maxWorkersPerTarget, maxWorkersPerModule, maxWorkerBodySize :: Int
maxWorkersPerTarget = 8
maxWorkersPerModule = 64
maxWorkerBodySize = 40

-- | A scalar literal by identity: floats by exact bits, never by 'Double' order.
data ScalarConstant
    = ScalarInt !Integer
    | ScalarFloat !Word64
    | ScalarChar !Char
    deriving (Eq, Ord, Show)

-- | The target and, per parameter, the constant it is specialized to.
type Key = (Identifier, [Maybe ScalarConstant])

workerMarker :: Text
workerMarker = "$ww"

isWorker :: Identifier -> Bool
isWorker (Identifier name) = workerMarker `Text.isInfixOf` name

workerOwner :: Identifier -> Identifier
workerOwner (Identifier name) = Identifier (fst (Text.breakOn workerMarker name))

workerWrapperLCNF :: CModule -> Either WorkerWrapperError (CModule, WorkerWrapperStats)
workerWrapperLCNF cmodule = do
    either (Left . WorkerWrapperInvalidInput) Right (lintClosedLCNF cmodule)
    let declarations = cmoduleDeclarations cmodule
        siteCounts =
            Map.fromListWith (+)
                [ (key, 1 :: Int)
                | declaration <- Map.elems declarations
                , (target, arguments) <- sitesOf (funBody declaration)
                , Just key <- [siteKey declarations target arguments]
                ]
        existing = filter isWorker (Map.keys declarations)
        start =
            Chosen
                { chosenWorkers = Map.empty
                , chosenNames = Map.keysSet declarations
                , chosenPerTarget = Map.fromListWith (+) [(workerOwner name, 1) | name <- existing]
                , chosenTotal = length existing
                , chosenStats = mempty
                }
        chosen = foldl' (choose declarations) start (Map.toAscList siteCounts)
        accepted = chosenWorkers chosen
        rewritten = Map.map (\declaration -> declaration{funBody = rewriteCode declarations accepted (funBody declaration)}) declarations
        workers =
            Map.fromList
                [ (name, buildWorker (rewritten Map.! target) constants name)
                | ((target, constants), name) <- Map.toList accepted
                ]
        result = cmodule{cmoduleDeclarations = Map.union rewritten workers}
    either (Left . WorkerWrapperInvalidOutput) Right (lintClosedLCNF result)
    pure (result, chosenStats chosen)

data Chosen = Chosen
    { chosenWorkers :: !(Map Key Identifier)
    , chosenNames :: !(Set Identifier)
    , chosenPerTarget :: !(Map Identifier Int)
    , chosenTotal :: !Int
    , chosenStats :: !WorkerWrapperStats
    }

choose :: Map Identifier FunDecl -> Chosen -> (Key, Int) -> Chosen
choose declarations state (key@(target, constants), sites)
    | oversized || perTarget >= maxWorkersPerTarget || chosenTotal state >= maxWorkersPerModule =
        state{chosenStats = chosenStats state <> mempty{workerCandidates = 1, workerSkippedCandidates = 1}}
    | otherwise =
        state
            { chosenWorkers = Map.insert key name (chosenWorkers state)
            , chosenNames = Set.insert name (chosenNames state)
            , chosenPerTarget = Map.insertWith (+) target 1 (chosenPerTarget state)
            , chosenTotal = chosenTotal state + 1
            , chosenStats = chosenStats state <> WorkerWrapperStats 1 1 sites 0
            }
  where
    -- Each specialized parameter adds one literal binding to the worker body.
    oversized = maybe True (\declaration -> codeSize (funBody declaration) + length [() | Just _ <- constants] > maxWorkerBodySize) (Map.lookup target declarations)
    perTarget = Map.findWithDefault 0 target (chosenPerTarget state)
    name = freeName target (chosenNames state)

-- | The first unused @target$wwN@.
freeName :: Identifier -> Set Identifier -> Identifier
freeName target used = go 0
  where
    go index =
        let candidate = workerName target index
         in if Set.member candidate used then go (index + 1 :: Int) else candidate

workerName :: Identifier -> Int -> Identifier
workerName (Identifier target) index = Identifier (target <> workerMarker <> Text.pack (show index))

scalarConstant :: Literal -> Maybe ScalarConstant
scalarConstant literal = case literal of
    LitInt n -> Just (ScalarInt n)
    LitFloat x -> Just (ScalarFloat (floatBits x))
    LitChar c -> Just (ScalarChar c)
    LitString _ -> Nothing

constantLiteral :: ScalarConstant -> Literal
constantLiteral constant = case constant of
    ScalarInt n -> LitInt n
    ScalarFloat bits -> LitFloat (floatFromBits bits)
    ScalarChar c -> LitChar c

-- | The specialization key of an exact saturated call, if it has one.
siteKey :: Map Identifier FunDecl -> Identifier -> [Arg] -> Maybe Key
siteKey declarations target arguments = do
    declaration <- Map.lookup target declarations
    guard (not (isWorker target) && length arguments == length (funParams declaration))
    let constants = zipWith3 (constantAt declaration) [0 ..] (funParams declaration) arguments
    guard (any isJust constants)
    pure (target, constants)
  where
    constantAt declaration index param argument = case argument of
        ALit literal | index >= funDictArity declaration && paramRep param == RBoxed -> scalarConstant literal
        _ -> Nothing

-- | Every direct and tail call target with its arguments, in code order.
sitesOf :: Code -> [(Identifier, [Arg])]
sitesOf code = case code of
    CLet _ value rest -> valueSites value ++ sitesOf rest
    CLetRec bindings rest -> concatMap (valueSites . snd) bindings ++ sitesOf rest
    CJoin _ _ rhs body -> sitesOf rhs ++ sitesOf body
    CCase _ alternatives -> concatMap (sitesOf . altCode) alternatives
    CInc _ rest -> sitesOf rest
    CDec _ rest -> sitesOf rest
    CTailCall target arguments -> [(target, arguments)]
    _ -> []
  where
    valueSites value = case value of
        LValDirect target arguments -> [(target, arguments)]
        LValClosure _ body -> sitesOf body
        _ -> []

altCode :: Alt -> Code
altCode alternative = case alternative of
    AltCtor _ _ body -> body
    AltLit _ body -> body
    AltDefault body -> body

rewriteCode :: Map Identifier FunDecl -> Map Key Identifier -> Code -> Code
rewriteCode declarations accepted = go
  where
    go code = case code of
        CLet param value rest -> CLet param (rewriteValue value) (go rest)
        CLetRec bindings rest -> CLetRec [(param, rewriteValue value) | (param, value) <- bindings] (go rest)
        CJoin join params rhs body -> CJoin join params (go rhs) (go body)
        CCase scrutinee alternatives -> CCase scrutinee (map goAlternative alternatives)
        CInc v rest -> CInc v (go rest)
        CDec v rest -> CDec v (go rest)
        CTailCall target arguments -> case redirect target arguments of
            Just (worker, kept) -> CTailCall worker kept
            Nothing -> code
        _ -> code
    goAlternative alternative = case alternative of
        AltCtor tag binders body -> AltCtor tag binders (go body)
        AltLit literal body -> AltLit literal (go body)
        AltDefault body -> AltDefault (go body)
    rewriteValue value = case value of
        LValDirect target arguments -> case redirect target arguments of
            Just (worker, kept) -> LValDirect worker kept
            Nothing -> value
        LValClosure params body -> LValClosure params (go body)
        _ -> value
    redirect target arguments = do
        key@(_, constants) <- siteKey declarations target arguments
        worker <- Map.lookup key accepted
        pure (worker, [argument | (Nothing, argument) <- zip constants arguments])

-- | A copy of the target without the specialized parameters, which are bound
-- to their literals in original parameter order before the original body.
buildWorker :: FunDecl -> [Maybe ScalarConstant] -> Identifier -> FunDecl
buildWorker target constants name =
    target
        { funName = name
        , funParams = [param | (Nothing, param) <- zip constants (funParams target)]
        , funBody = foldr bindConstant (funBody target) [(param, constant) | (Just constant, param) <- zip constants (funParams target)]
        , funIsGlobal = False
        }
  where
    bindConstant (param, constant) rest = CLet param (LValArg (ALit (constantLiteral constant))) rest
