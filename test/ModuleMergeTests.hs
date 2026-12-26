{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-26
module ModuleMergeTests (testModuleMerge) where

import qualified Control.Exception as Exception
import Control.Monad (forM_, unless)
import Data.Either (isRight)
import Data.Text (Text)
import qualified Data.Text as Text
import qualified Data.Text.IO as TextIO
import qualified Module
import System.Directory (createDirectoryIfMissing, getTemporaryDirectory, removePathForcibly)
import System.Exit (exitFailure)
import TypeChecker (Context)

{- | what a scenario must produce: a name conflict that names the clashing
declaration and both modules, a plain type error, or a successful load.
-}
data Expectation
    = Conflict Text [Text]
    | TypeRejected
    | SignatureMissing Text
    | Loads

-- | one set of module files, the entry module, and the result it must give.
data Scenario = Scenario
    { scenarioLabel :: String
    , scenarioFiles :: [(FilePath, [Text])]
    , scenarioEntry :: FilePath
    , scenarioExpectation :: Expectation
    }

{- | runs every module merge scenario and the session merge scenarios, then
exits with a failure if any of them gives the wrong verdict.
-}
testModuleMerge :: IO ()
testModuleMerge = do
    scenarioFailures <- concat <$> traverse checkScenario scenarios
    sessionFailures <- checkSessionScenarios
    let failures = scenarioFailures ++ sessionFailures
    forM_ failures (putStrLn . ("FAIL: module merge: " ++))
    unless (null failures) exitFailure

-- | a data type with no constructors and a function that eliminates it.
emptyLibrary :: [Text]
emptyLibrary =
    [ "data E :: Type where {}"
    , ""
    , "absurdE :: E -> Void"
    , "absurdE e = case e of {}"
    ]

-- | a data type with the same name as the empty one but one constructor.
inhabitedLibrary :: [Text]
inhabitedLibrary =
    [ "data E :: Type where"
    , "    MkE :: E"
    ]

-- | a module that other modules reach through a diamond.
commonLibrary :: [Text]
commonLibrary =
    [ "import prelude"
    , "data Q :: Type where"
    , "    MkQ :: Q"
    ]

{- | every scenario: same-name declarations of each kind reached by each import
form must conflict, and unrelated or shared modules must keep loading.
-}
scenarios :: [Scenario]
scenarios =
    [ conflict
        "qualified imports of one type name"
        "E"
        ["LibE.amb", "LibF.amb"]
        mainFiles
        [ "import qualified LibE as E"
        , "import qualified LibF as F"
        , ""
        , "bad :: Void"
        , "bad = E.absurdE F.MkE"
        ]
    , conflict
        "qualified imports in the other order"
        "E"
        ["LibE.amb", "LibF.amb"]
        mainFiles
        [ "import qualified LibF as F"
        , "import qualified LibE as E"
        , ""
        , "bad :: Void"
        , "bad = E.absurdE F.MkE"
        ]
    , conflict
        "unqualified imports"
        "E"
        ["LibE.amb", "LibF.amb"]
        mainFiles
        ["import LibE", "import LibF"]
    , conflict
        "aliased imports"
        "E"
        ["LibE.amb", "LibF.amb"]
        mainFiles
        ["import qualified LibE as X", "import qualified LibF as Y"]
    , conflict
        "selective imports that skip the type"
        "E"
        ["LibE.amb", "LibF.amb"]
        mainFiles
        ["import LibE (absurdE)", "import LibF (MkE)"]
    , conflict
        "hiding imports that hide the type"
        "E"
        ["LibE.amb", "LibF.amb"]
        mainFiles
        ["import LibE hiding (E)", "import LibF hiding (E)"]
    , conflict
        "one side reached through an intermediate module"
        "E"
        ["LibE.amb", "LibF.amb"]
        ( mainFiles
            ++ [("Mid.amb", ["import qualified LibE as E", "", "viaMid :: E.E -> Void", "viaMid = E.absurdE"])]
        )
        ["import qualified Mid as M", "import qualified LibF as F"]
    , conflict
        "both sides reached through intermediate modules"
        "E"
        ["LibE.amb", "LibF.amb"]
        ( mainFiles
            ++ [("MidE.amb", ["import LibE"]), ("MidF.amb", ["import LibF"])]
        )
        ["import qualified MidE as M", "import qualified MidF as N"]
    , conflict
        "a definition that stands for a type"
        "T"
        ["TA.amb", "TB.amb"]
        [ ("TA.amb", ["import prelude", "T :: Type", "T = Void", "ta :: T -> Void", "ta x = x"])
        , ("TB.amb", ["import prelude", "T :: Type", "T = Bool", "tb :: T", "tb = True"])
        ]
        ["import prelude", "import qualified TA as A", "import qualified TB as B", "bad :: Void", "bad = A.ta B.tb"]
    , conflict
        "two definitions of one name that conflate"
        "flag"
        ["ModA.amb", "ModB.amb"]
        [ ("ModA.amb", ["import prelude", "flag :: Bool", "flag = False"])
        , ("ModB.amb", ["import prelude", "flag :: Bool", "flag = True"])
        ]
        ["import prelude", "import qualified ModA as A", "import qualified ModB as B", "bad :: Id Bool A.flag B.flag", "bad = Refl"]
    , conflict
        "constructors of one name in different types"
        "K"
        ["G1.amb", "G2.amb"]
        [ ("G1.amb", ["data G1 :: Type where", "    K :: G1"])
        , ("G2.amb", ["data G2 :: Type where", "    K :: G2"])
        ]
        ["import qualified G1 as A", "import qualified G2 as B"]
    , conflict
        "records of one name"
        "R"
        ["R1.amb", "R2.amb"]
        [ ("R1.amb", ["import prelude", "record R :: Type where", "    val :: Void"])
        , ("R2.amb", ["import prelude", "record R :: Type where", "    val :: Unit"])
        ]
        ["import qualified R1 as A", "import qualified R2 as B"]
    , conflict
        "classes of one name"
        "C"
        ["C1.amb", "C2.amb"]
        [ ("C1.amb", ["import prelude", "class C a where", "    m :: a -> Void"])
        , ("C2.amb", ["import prelude", "class C a where", "    m :: a -> Unit"])
        ]
        ["import qualified C1 as A", "import qualified C2 as B"]
    , conflict
        "type synonyms of one name"
        "S"
        ["S1.amb", "S2.amb"]
        [ ("S1.amb", ["import prelude", "type S = Void"])
        , ("S2.amb", ["import prelude", "type S = Bool"])
        ]
        ["import qualified S1 as A", "import qualified S2 as B"]
    , conflict
        "a module that redeclares a prelude type"
        "Bool"
        ["prelude.amb", "MyBool.amb"]
        [("MyBool.amb", ["data Bool :: Type where", "    Yes :: Bool"])]
        ["import qualified prelude as P", "import qualified MyBool as M"]
    , conflict
        "a module that redeclares a prelude constructor"
        "True"
        ["prelude.amb", "MyFlag.amb"]
        [("MyFlag.amb", ["data Flag :: Type where", "    True :: Flag"])]
        ["import qualified prelude as P", "import qualified MyFlag as M"]
    , conflict
        "a number and a proposition of one name"
        "w"
        ["W1.amb", "W2.amb"]
        [ ("W1.amb", ["import prelude", "w :: Nat", "w = Zero"])
        , ("W2.amb", ["import prelude", "data P :: Prop where", "    MkP :: P", "w :: P", "w = MkP"])
        ]
        ["import prelude", "import qualified W1 as A", "import qualified W2 as B"]
    , Scenario "a module that redeclares a builtin type" [("MyIO.amb", ["data IO :: Type where", "    MkIO :: IO"])] "MyIO.amb" TypeRejected
    , Scenario
        "the entry redeclares a name a hidden import owns"
        (("LibE.amb", emptyLibrary) : [("main.amb", ["import qualified LibE as E", "data E :: Type where", "    MkE :: E"])])
        "main.amb"
        TypeRejected
    , loads
        "a diamond that reaches one module twice"
        [ ("Common.amb", commonLibrary)
        , ("L.amb", ["import Common", "lv :: Q", "lv = MkQ"])
        , ("R.amb", ["import Common", "rv :: Q", "rv = MkQ"])
        ]
        ["import qualified L as A", "import qualified R as B", "import qualified Common as C", "", "ok :: C.Q", "ok = A.lv"]
    , loads
        "one module under three aliases"
        [("Common.amb", commonLibrary)]
        ["import qualified Common as A", "import qualified Common as B", "import Common", "", "ok :: Q", "ok = A.MkQ"]
    , loads
        "modules with disjoint names"
        [ ("D1.amb", ["import prelude", "data Q1 :: Type where", "    MkQ1 :: Q1"])
        , ("D2.amb", ["import prelude", "data Q2 :: Type where", "    MkQ2 :: Q2"])
        ]
        ["import D1", "import D2", "", "ok :: Q1", "ok = MkQ1"]
    , conflict
        "records whose field selectors share a name"
        "val"
        ["R1.amb", "R2.amb"]
        [ ("R1.amb", ["import prelude", "record R1 :: Type where", "    val :: Void"])
        , ("R2.amb", ["import prelude", "record R2 :: Type where", "    val :: Unit"])
        ]
        ["import qualified R1 as A", "import qualified R2 as B"]
    , Scenario
        "a top-level signature without a definition"
        [("Orphan.amb", ["import prelude", "assumed :: Id Bool True False"])]
        "Orphan.amb"
        (SignatureMissing "assumed")
    , Scenario
        "an imported module has a signature without a definition"
        [ ("Orphan.amb", ["import prelude", "assumed :: Id Bool True False"])
        , ("main.amb", ["import prelude", "import Orphan"])
        ]
        "main.amb"
        (SignatureMissing "assumed")
    , loads
        "a signature followed by its body"
        []
        ["import prelude", "localIdentity :: Nat -> Nat", "localIdentity x = x"]
    , loads
        "a class method signature has no top-level definition"
        []
        ["import prelude", "class Unprovided a where", "    require :: a -> Unit"]
    , loads
        "a partial signature has a partial definition"
        []
        ["import prelude", "partial spinId :: Id Nat Zero Zero -> Id Nat Zero Zero", "spinId p = spinId p"]
    , loads
        "qualified values with distinct names keep their own values"
        [ ("OneA.amb", ["import prelude", "flagA :: Bool", "flagA = False"])
        , ("OneB.amb", ["import prelude", "flagB :: Bool", "flagB = True"])
        ]
        ["import prelude", "import qualified OneA as A", "import qualified OneB as B", "", "p :: Id Bool B.flagB True", "p = Refl"]
    ]
  where
    mainFiles = [("LibE.amb", emptyLibrary), ("LibF.amb", inhabitedLibrary)]
    conflict label name modules files mainLines =
        Scenario label (files ++ [("main.amb", mainLines)]) "main.amb" (Conflict name modules)
    loads label files mainLines =
        Scenario label (files ++ [("main.amb", mainLines)]) "main.amb" Loads

{- | writes a scenario into a fresh directory, loads its entry module, and
removes the directory. returns the failures the verdict produced.
-}
checkScenario :: Scenario -> IO [String]
checkScenario scenario = do
    result <- withScenarioDirectory (scenarioLabel scenario) $ \directory -> do
        writeModules directory (scenarioFiles scenario)
        Module.loadModule (directory ++ "/" ++ scenarioEntry scenario)
    pure (judge scenario result)

-- | compares one load result with the expectation of its scenario.
judge :: Scenario -> Either Module.ModuleError Context -> [String]
judge scenario result = case (scenarioExpectation scenario, result) of
    (Loads, Right _) -> []
    (Loads, Left err) -> [label ++ ": expected a clean load, got " ++ show err]
    (TypeRejected, Left (Module.ModuleTypeError _ _)) -> []
    (TypeRejected, other) -> [label ++ ": expected a type error, got " ++ summarize other]
    (SignatureMissing name, Left err)
        | name `Text.isInfixOf` Text.pack (show err) -> []
        | otherwise -> [label ++ ": expected an error naming " ++ Text.unpack name ++ ", got " ++ show err]
    (SignatureMissing name, Right _) -> [label ++ ": expected an error naming " ++ Text.unpack name ++ ", but the module loaded"]
    (Conflict name modules, Left (Module.ModuleNameConflict _ message))
        | all (`Text.isInfixOf` message) (quoted name : modules) -> []
        | otherwise -> [label ++ ": the message should name " ++ show name ++ " and " ++ show modules ++ ": " ++ Text.unpack message]
    (Conflict _ _, other) -> [label ++ ": expected a name conflict, got " ++ summarize other]
  where
    label = scenarioLabel scenario
    quoted name = "'" <> name <> "'"
    summarize (Right _) = "a clean load"
    summarize (Left err) = show err

{- | the session cases: a context that already owns a name must refuse an
import of another declaration of it, and loading the same file on top of its
own context must still work for unrelated modules.
-}
checkSessionScenarios :: IO [String]
checkSessionScenarios =
    withScenarioDirectory "session" $ \directory -> do
        writeModules
            directory
            [ ("LibE.amb", emptyLibrary)
            , ("LibF.amb", inhabitedLibrary)
            , ("Fresh.amb", ["data Fresh :: Type where", "    MkFresh :: Fresh"])
            , ("viaF.amb", ["import qualified LibF as F"])
            , ("viaFresh.amb", ["import qualified Fresh as Fresh"])
            ]
        sessionContext <- Module.loadModule (directory ++ "/LibE.amb")
        case sessionContext of
            Left err -> pure ["session context failed to load: " ++ show err]
            Right context -> do
                clash <- Module.loadModuleWithContext context (directory ++ "/viaF.amb")
                fine <- Module.loadModuleWithContext context (directory ++ "/viaFresh.amb")
                pure
                    ( [ "a session that owns E must refuse an import that declares E: " ++ either show (const "loaded") clash
                      | not (isConflict clash)
                      ]
                        ++ ["a session must accept an import with fresh names: " ++ either show (const "loaded") fine | not (isRight fine)]
                    )
  where
    isConflict (Left (Module.ModuleNameConflict _ message)) = all (`Text.isInfixOf` message) ["'E'", "LibF.amb"]
    isConflict _ = False

-- | creates a clean scratch directory for one scenario and always removes it.
withScenarioDirectory :: String -> (FilePath -> IO a) -> IO a
withScenarioDirectory label action = do
    temporary <- getTemporaryDirectory
    let directory = temporary ++ "/ambiguos-merge-" ++ map safeCharacter label
    Exception.bracket
        (removePathForcibly directory >> createDirectoryIfMissing True directory >> pure directory)
        removePathForcibly
        action
  where
    safeCharacter character
        | character `elem` (['a' .. 'z'] ++ ['A' .. 'Z'] ++ ['0' .. '9']) = character
        | otherwise = '-'

-- | writes each module file into the directory, one line per list entry.
writeModules :: FilePath -> [(FilePath, [Text])] -> IO ()
writeModules directory files =
    forM_ files $ \(name, contents) ->
        TextIO.writeFile (directory ++ "/" ++ name) (Text.unlines contents)
