module Main where

import Control.Monad         (when)
import Control.Monad.Reader  (runReaderT)
import Control.Monad.State
import Data.Bifunctor        (first, second)
import Data.IORef
import Data.List
import Data.List.Split
import Data.Semigroup        ()
import Data.String
import GHC.IO.Encoding       (setLocaleEncoding)
import Prettyprinter.Util    qualified as P
import System.Console.GetOpt
import System.Directory
import System.Environment
import System.Exit           (exitFailure, exitSuccess)
import System.FilePath
import System.IO             (BufferMode (..), hPutStr, hPutStrLn, hSetBuffering, stderr, stdout, utf8)

import Checker
import DesugarInfix          (desugarInfix)
import Errors
import Interp.Erased         as E
import Parser
import Printer
import Scope
import Syntax                hiding ((<.>))
import DesugarPatterns

-- ----------------------------------------------------------------------------
-- Options & flags

data Flags = Flags { evals :: [String], inputs :: [String], imports :: [String]
                   , doPrintHelpMessage, doShowProgress
                   , doTraceKindInference, doTraceInference
                   , doTraceEvaluation, doPrintTyped, printOkay
                   , doPrintKinds, doPrintMaps, doPrintInstantiations, doPrintIndices :: Bool }

emptyFlags :: Flags
emptyFlags = Flags [] [] [] False False False False False False False False False False False

interpretFlags = foldl (flip ($)) emptyFlags

options :: [OptDescr (Flags -> Flags)]
options = [ Option [] [] (ReqArg (\s f -> f { inputs = inputs f ++ [s]}) "FILE") "file to process"
          , Option ['e'] ["eval"] (ReqArg (\s f -> f { evals = evals f ++ splitOn "," s}) "SYMBOL") "symbol to evaluate"
          , Option ['i'] ["import"] (ReqArg (\s f -> f { imports = imports f ++ [s]}) "DIR") "directory to search"
          , Option ['t'] [] (NoArg (\f -> f { doPrintTyped = True })) "print typed terms"
          , Option [] ["okay"] (NoArg (\f -> f { printOkay = True })) "print okay after execution"
          , Option ['?'] ["help"] (NoArg (\f -> f { doPrintHelpMessage = True })) "print usage help and exit"
          , Option ['K'] ["trace-kind-inference"] (NoArg (\f -> f { doTraceKindInference = True })) "generate trace output in kind inference"
          , Option ['T'] ["trace-type-inference"] (NoArg (\f -> f { doTraceInference = True })) "generate trace output in type inference"
          , Option ['E'] ["trace-evaluation"] (NoArg (\f -> f { doTraceEvaluation = True })) "generate trace output from evaluation"
          , Option [] ["show-progress"] (NoArg (\f -> f {doShowProgress = True })) "show progress in type checking"
          , Option [] ["print-kinds"] (NoArg (\f -> f { doPrintKinds = True })) "print kind information"
          , Option [] ["print-maps"] (NoArg (\f -> f { doPrintMaps = True })) "print maps explicitly"
          , Option [] ["print-instantiations"] (NoArg (\f -> f { doPrintInstantiations = True })) "print instantiations explicitly"
          , Option [] ["print-indices"] (NoArg (\f -> f { doPrintIndices = True })) "print variables deBruijn indices"
          , Option [] ["reset"] (NoArg (const emptyFlags)) "reset flags" ]
unprog (Prog ds) = ds

-- ----------------------------------------------------------------------------
-- Parsing and import chasing

parseChasing :: [FilePath] -> [FilePath] -> IO [Decl Parsed]
parseChasing additionalImportDirs fs =
  do fs' <- mapM findStartingPoint fs
     evalStateT (chase fs') [] where

  chase :: [([String], FilePath)] -> StateT [FilePath] IO [Decl Parsed]
  chase [] = return []
  chase ((moduleName, fn) : fns) =
    do already <- get
       if fn `elem` already
       then chase fns
       else do
          (imports, decls) <- unprog <$> liftIO (parse fn moduleName =<< readFile fn)
          importFns <- mapM (liftIO . findImport) imports
          imported <- chase importFns
          modify (fn :)
          ((imported ++ decls) ++) <$> chase fns

  findImport :: String -> IO ([String], FilePath)
  findImport s = check importDirs
    where moduleName = splitOn "." s
          fn = foldr1 (</>) moduleName <.> "ro"
          importDirs = "." : additionalImportDirs
          check (d : ds) =
            do exists <- doesPathExist (d </> fn)
               if exists then return (reverse moduleName, d </> fn) else check ds
          check [] =
            do hPutStrLn stderr $ "import not found: " ++ s
               exitFailure

  findStartingPoint :: String -> IO ([String], FilePath)
  findStartingPoint s
    | takeExtension s == ".ro" = return ([takeBaseName s], s)
    | otherwise                = findImport s

-- ----------------------------------------------------------------------------
-- main

main :: IO ()
main = do setLocaleEncoding utf8
          nowArgs <- getArgs
          configFile <- ("." ++) . dropExtension <$> getProgName
          globalArgs <- wordsIfExists =<< getXdgDirectory XdgConfig configFile
          globalArgs' <- wordsIfExists =<< getXdgDirectory XdgConfig ".rosi"
          localArgs <- wordsIfExists configFile
          localArgs' <- wordsIfExists ".rosi"
          flags <-
             case getOpt (ReturnInOrder (\s f -> f { inputs = inputs f ++ [s]})) options (globalArgs' ++ localArgs' ++ globalArgs ++ localArgs ++ nowArgs) of
               (flags, [], []) -> return (interpretFlags flags)
               (_, _, errs) -> do hPutStrLn stderr (concat errs)
                                  printUsage
                                  exitFailure
          when (doPrintHelpMessage flags) $ printUsage >> exitSuccess
          writeIORef traceKindInference (doTraceKindInference flags)
          writeIORef traceTypeInference (doTraceInference flags)
          writeIORef E.traceEvaluation (doTraceEvaluation flags)
          when (doTraceInference flags || doTraceEvaluation flags) $
            hSetBuffering stdout NoBuffering
          when (doShowProgress flags) $
            hSetBuffering stderr NoBuffering
          decls <- parseChasing (imports flags) (inputs flags)
          dePatterned <- reportErrors flags $ mapM desugarPatterns decls
          scoped <- reportErrors flags $ runScopeM $ scopeProg dePatterned
          deOpped <- reportErrors flags $ mapM desugarInfix scoped
          checked <- goCheck flags [] [] [] deOpped
          when (doPrintTyped flags) $
            mapM_ (putDocWLn 120 flags . pprTyping) checked
          evaled <- goEvalE ([], []) checked
          let output = filter ((`elem` evals flags) . head . fst) evaled
          sequence_ [putStrLn $ stringFromQName x ++ " = " ++ show v | (x, v) <- output]
          when (printOkay flags) $ putStrLn "okay"
  where
    goCheck :: Flags -> KCtxt -> PCtxt -> TCtxt -> [Decl DeOpped] -> IO [(QName, Ty, [Pred], Term Checked)]
    goCheck flags _ _ _ [] =
      do when (doShowProgress flags) $ hPutStr stderr ('\r' : replicate 80 ' ' ++ "\r")
         return []
    goCheck flags d p g (TyDecl x k t : ds) =
      do t' <- flatten . fst =<< reportErrors flags =<< runCheckM' d p g (typeErrorContext (ErrContextDefn x . ErrContextType t) $ toCheckM (implicitConstraints True t k))
           -- Shouldn't be any holes in types...
         goCheck flags (KBDefn { kbKind = k, kbDefn = t' } : d) p g ds
    goCheck flags d p g (TmDecl v mt te _ : ds) =
      do when (doShowProgress flags) $
           let s = intercalate "." (reverse v)
           in hPutStr stderr ("\r" ++ s ++ replicate (80 - length s) ' ')
         (te', ty', holes) <-
           case mt of
             Nothing ->
               do ((te', ty), holes) <- reportErrors flags =<< runCheckM' d p g (typeErrorContext (ErrContextDefn v . ErrContextTerm te) $ checkTop te Nothing)
                  ty' <- flatten ty
                  return (te', ty', holes)
             Just ty ->
               do ty' <- flatten . fst =<< reportErrors flags =<< runCheckM' d p g (typeErrorContext (ErrContextDefn v . ErrContextType ty) $ fst <$> (normalize [] =<< toCheckM (implicitConstraints True ty KType)))
                  (te', holes) <- reportErrors flags =<< runCheckM' d p g (typeErrorContext (ErrContextDefn v . ErrContextTerm te) $ fst <$> checkTop te (Just ty'))
                  return (te', ty', holes)
         te'' <- flatten te'
         reportHoles flags holes
         let unpackExistential =
               let (existentials, (assumed, t')) = second existsQuals $ existsBinders ty'
                   d' = [KBVar k 0 | (_, Just k) <- existentials] ++ d
                   p' = [(p, VVar i) | p <- assumed | i <- [0..]] ++ map (first (shiftN 0 (length existentials))) (shiftPC (length assumed) p)
                   g' = (v, t') : shiftE (length existentials) g
               in ((v, ty', assumed, te'') :) <$> goCheck flags d' p' g' (shiftN 0 (length existentials) ds)
         case ty' of
           TExists {}  -> unpackExistential
           TExistsP {} -> unpackExistential
           _           -> ((v, ty', [], te'') :) <$> goCheck flags d p ((v, ty') : g) ds

    goEvalE :: Env -> [(QName, Ty, [Pred], Term Checked)] -> IO [(QName, Value)]
    goEvalE _ [] = return []
    goEvalE h ((x, t, ps, m) : ds)
      | hasHoles m = return []
      | otherwise =
        do m' <- flatten m
           let v = E.eval h m'
           if null ps
           then ((x, v) :) <$> goEvalE (second (v :) h) ds
           else let (qs, v') = peel ps v
                in ((x, v) :) <$> goEvalE ((qs, [v']) <> h) ds
      where peel [] v                 = ([], v)
            peel (_ : ps) (VPack q v) = first (q :) (peel ps v)
            peel ps v                 = error $ "unexpected peel " ++ show ps ++ " " ++ show v
    thirdM f (a, b, c) = (a, b,) <$> f c

    reportHoles :: Flags -> [(String, Ty, TCtxt)] -> IO ()
    reportHoles flags = mapM_ reportHole where
      reportHole (s, t, tcin) =
        do t' <- flatten t
           locals' <- mapM (\(x, t) -> (x,) <$> flatten t) locals
           putDocWLn 120 flags $
             if null locals'
             then nest 4 $ fillSep [ if null s then "Found hole with type" else "Found hole" <+> fromString s <+> "with type"
                                   , ppr t']
             else vsep [ nest 4 $ fillSep [ if null s then "Found hole with type" else "Found hole" <+> fromString s <+> "with type"
                                          , ppr t']
                       , nest 4 $ vsep ("Local variables in scope:" :
                                       [ppr x <:> ppr t | (x, t) <- locals']) ]

        where locals = filter (\(x, t) -> length x == 2 && null (head (tail x))) tcin

    wordsIfExists :: FilePath -> IO [String]
    wordsIfExists fn =
      do exists <- doesFileExist fn
         if exists then words <$> readFile fn else return []

    printUsage =
      do exeName <- getProgName
         let exeName' | dropExtension exeName == "cabal" = "cabal run Rosi --"
                      | otherwise                        = exeName
         putStrLn (usageInfo ("Usage:\n\n\t" ++ exeName' ++ " FILES OPTIONS\n\n\
                              \where FILES are Rose modules, either file names or module names\n\
                              \and the available options are:\n") (tail options))

reportErrors :: Flags -> Either Error t -> IO t
reportErrors flags (Left err) =
  do putDocWLn 120 flags (pprTypeError err)
     exitFailure
reportErrors _ (Right x) = return x

putDocWLn :: Int -> Flags -> RDoc ann -> IO ()
putDocWLn n f d = do P.putDocW n =<< runReaderT d (PO {level = 0, printKinds = doPrintKinds f, printMaps = doPrintMaps f, printInstantiations = doPrintInstantiations f, printIndices = doPrintIndices f})
                     putStrLn ""
