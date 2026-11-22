{-# LANGUAGE OverloadedStrings #-}
{-# OPTIONS_GHC -Wno-unrecognised-pragmas #-}
{-# HLINT ignore "Eta reduce" #-}
module Printer where

import Control.Monad.Reader
import Data.IORef                  (readIORef)
import Data.List                   (intercalate)
import Data.String
import Prettyprinter               qualified as P
import Prettyprinter.Render.String qualified as P
import System.IO.Unsafe

import Errors
import Syntax

data PrinterOptions = PO { level :: Int, printKinds :: Bool, printMaps :: Bool, printInstantiations :: Bool, printIndices :: Bool }
type RDoc ann = ReaderT PrinterOptions IO (P.Doc ann)

instance Semigroup (RDoc ann) where
  (<>) = liftA2 (<>)

instance Monoid (RDoc ann) where
  mempty = return mempty

instance IsString (RDoc ann) where
  fromString = pure . fromString

class Printable t where
  ppr :: t -> RDoc ann

ppre :: P.Pretty a => a -> RDoc ann
ppre = pure . P.pretty

ifM :: Monad m => m Bool -> m a -> m a -> m a -- this seems to be defined in a bunch of random places
ifM mb m0 m1 = do b <- mb; if b then m0 else m1

with :: Int -> RDoc ann -> RDoc ann
with n d =
  ifM (asks ((n >=) . level)) d (P.parens <$> at 0 d)

at :: Int -> RDoc ann -> RDoc ann
at n d = local (\po -> po {level = n}) d

sep :: [RDoc ann] -> RDoc ann
sep = fmap P.sep . sequence

vsep, vcat, hsep :: [RDoc ann] -> RDoc ann
vsep = fmap P.vsep . sequence
vcat = fmap P.vcat . sequence
hsep = fmap P.hsep . sequence

fillSep :: [RDoc ann] -> RDoc ann
fillSep = fmap P.fillSep . sequence

hang, nest, indent :: Int -> RDoc ann -> RDoc ann
hang = fmap . P.hang
nest = fmap . P.nest
indent = fmap . P.indent

-- copied from Prettyprinter library... fun puzzle: how to properly lift this through the reader monad...
punctuate :: RDoc ann -> [RDoc ann] -> [RDoc ann]
punctuate p = go where
    go []     = []
    go [d]    = [d]
    go (d:ds) = (d <> p) : go ds

(<+>) :: RDoc ann -> RDoc ann -> RDoc ann
(<+>) = liftA2 (P.<+>)

(<:>) :: RDoc ann -> RDoc ann -> RDoc ann
x <:> y = fillSep [x <+> pure P.colon, y]

braces, brackets, parens :: RDoc ann -> RDoc ann
braces = fmap P.braces
brackets = fmap P.brackets
parens = fmap P.parens

stringFromQName :: QName -> String
stringFromQName [x]     = x
stringFromQName [x, ""] = x
stringFromQName xs      = intercalate "." (reverse xs)

instance Printable QName where
  ppr = ppre . stringFromQName


instance Printable Kind where
  ppr KType = "*"
  ppr KLabel = "L"
  ppr (KRow k) = "R[" <> ppr k <> "]"
  ppr (KFun k1 k2) = with 0 $ fillSep [at 1 (ppr k1) <+> "->", ppr k2]
  ppr (KUnif (Goal (s, mkr))) =
    do mk <- liftIO (readIORef mkr)
       case mk of
         Nothing -> "%" <> ppre s
         Just k  -> ppr k

-- Precedence table:
--   forall, lambda   0
--   :=               1
--   =>, ->           2
--   application      3

-- TODO: fix precedence in printing
-- TODO: I think the precedence above is not what the parser implements

instance Printable Level where
  ppr (Lv i) = ppre i
  ppr Top    = pure "T"

instance Printable UVar where
  ppr (UV n l (Goal (s, rmt)) k) =
    do mt <- liftIO (readIORef rmt)
       case mt of
         Just t -> ppr (shiftN 0 n t)
         Nothing ->
           do pk <- asks printKinds
              let name = "%" <> ppre s <> "@" <> ppr l <>
                         if n > 0 then "^" <> ppre n else mempty
              if pk
              then name <:> (P.align <$> ppr k)
              else name

instance Printable TyCon where
  ppr Pi = "Pi"
  ppr Sigma = "Sigma"
  ppr (Mu Unexpanded) = "Mu"
  ppr (Mu (Expanded n)) = "Mu [" <> ppre n <> "]"
  ppr (TCUnif g) =
    do mk <- liftIO (readIORef (goalRef g))
       case mk of
         Just k  -> ppr k
         Nothing -> ppre (goalName g)

getTupleContents :: [Ty] -> Int -> Maybe [Ty]
getTupleContents [] 1 = Nothing
getTupleContents [] n = Just []
getTupleContents (TLabeled (TLab l) t:ts) n | show n == l = (t:) <$> getTupleContents ts (n + 1)
getTupleContents _ _ = Nothing

instance Printable Ty where
  ppr (TVar n x) = do pi <- asks printIndices
                      if pi
                        then ppr x <> "_" <> ppre n
                        else ppr x
  ppr (TUnif v) = ppr v
  ppr TFun = "(->)"
  ppr (TForall x (Just k) t) = with 0 $ nest 2 $ fillSep ["forall" <+> ppre x <:> ppr k <> ".", ppr t]
  ppr (TForall x Nothing t) = with 0 $ nest 2 $ fillSep ["forall" <+> ppre x <> ".", ppr t]
  ppr (TThen p t) = fillSep [ppr p <+> "=>", ppr t]
  ppr (TExists x (Just k) t) = with 0 $ nest 2 $ fillSep ["exists" <+> ppre x <:> ppr k <> ".", ppr t]
  ppr (TExists x Nothing t) = with 0 $ nest 2 $ fillSep ["exists" <+> ppre x <> ".", ppr t]
  ppr (TExistsP p t) = with 0 $ nest 2 $ fillSep ["exists" <+> ppr p <+> "=>", ppr t]
  ppr (TLam x (Just k) t) = with 0 $ nest 2 $ fillSep ["\\" <> ppre x <:> ppr k <> ".", ppr t]
  ppr (TLam x Nothing t) = with 0 $ nest 2 $ fillSep ["\\" <> ppre x <> ".", ppr t]
  ppr (TApp (TApp TFun t) u) = with 2 $ fillSep [at 3 (ppr t) <+> "->", ppr u]
  ppr (TApp t u) = with 3 $ fillSep [at 3 (ppr t), at 4 (ppr u)]
  ppr (TLab s) = "'" <> ppre s
  ppr (TSing t) = "#" <> at 5 (ppr t)
  ppr (TLabeled l t) = fillSep [ppr l <+> ":=", ppr t]
  ppr (TRow ts) = braces (fillSep (punctuate "," (map ppr ts)))
  -- Special cases:
  -- Nat = Mu (\n : *. Sigma {'Succ := n, 'Zero := Pi {}})}
  ppr (TConApp (Mu Unexpanded) (TLam _ (Just KType) (TConApp Sigma (TRow [TLabeled (TLab "Succ") (TVar _ _),TLabeled (TLab "Zero") (TConApp Pi (TRow []))])))) = "Nat"
  -- Special case for Maybe type
  -- Maybe a = Sigma { 'Nothing := Unit, 'Just := a }
  ppr (TConApp Sigma (TRow [TLabeled (TLab "Just") t, TLabeled (TLab "Nothing") (TConApp Pi (TRow []))])) = "Maybe" <+> at 4 (ppr t)
  -- Special case for Bool type
  -- Bool = Sigma { 'True := Unit, 'False := Unit }
  ppr (TConApp Sigma (TRow [TLabeled (TLab "False") (TConApp Pi (TRow [])),TLabeled (TLab "True") (TConApp Pi (TRow []))])) = "Bool"
  -- Special case for Unit type
  -- Unit = Pi {}
  ppr (TConApp Pi (TRow [])) = "Unit"
  -- Special case for Tuple type
  -- Tuple = \ t ... . Pi {'1 := t , ...}
  ppr (TConApp Pi (TRow entries)) | Just ts <- getTupleContents entries 1 = parens (fillSep (punctuate "," (map ppr ts)))
  -- Special case for List type
  -- List = \a. Mu ((\a. Sigma { 'Nil := Const Unit, 'Cons := \l. Pair a l }) a)
  ppr (TConApp (Mu _) (TConApp Sigma (TRow [
                        TLabeled (TLab "Cons") (TLam _ (Just KType) (TConApp Pi (TRow [TLabeled (TLab "1") t, TLabeled (TLab "2") (TVar 0 _)]))),
                        TLabeled (TLab "Nil") (TLam _ (Just KType) (TConApp Pi (TRow [])))])))
                        = "List" <+> at 4 (ppr (shiftN 0 (-1) t))
  ppr (TConApp k t) = ppr k <+> at 4 (ppr t)
  ppr (TMap t) =
    do b <- asks printMaps
       if b then "map" <+> ppr t else ppr t
  ppr (TMapApp t) =
    do b <- asks printMaps
       if b then "map_arg" <+> ppr t else ppr t
  ppr TString = "String"
  ppr (TInst is t) =
    do b <- asks printInstantiations
       if b
       then do with 3 $ fillSep (brackets (sep (punctuate "," (map pprI is))) : [ppr t])
       else ppr t
    where pprI (TyArg t)  = "@" <> parens (ppr t)
          pprI (PrArg _)  = mempty
          pprI (TyPack t) = "@!" <> parens (ppr t)
          pprI (PrPack _) = mempty
          pprI (Unknown n (Goal (s, r))) =
            do minst <- liftIO $ readIORef r
               case minst of
                 Nothing -> "^" <> ppre n <> "%" <> ppre s
                 Just is -> sep (punctuate "," (map pprI $ shiftN 0 n is))

  ppr (TCompl r0 r1) = fillSep [ppr r0 <+> "-", ppr r1]
  ppr (TPlus y z) = fillSep [parens (ppr y) <+> "+", parens (ppr z)] -- oops, need a precedence table...
  ppr (TConOrd k rel t) = ppr k <> pprel rel <+> at 4 (ppr t) where
    pprel Geq = ">"
    pprel Leq = "<"

instance Printable Pred where
  ppr :: Pred -> RDoc ann
  ppr (PLeq t u)    = fillSep [ppr t <+> "<", ppr u ]
  ppr (PPlus t u v) = fillSep [ppr t <+> "+", ppr u <+> "~", ppr v]
  ppr (PEq t u)     = fillSep [ppr t <+> "~", ppr u]
  ppr (PFold z)     = fillSep ["Fold", ppr z]

-- Precedence table:
--   lambda           0
--   ++, |            1
--   :=               2
--   application      3

class FromPeano a where
  fromPeano :: a -> Maybe Int

instance FromPeano Term where
  fromPeano :: Term -> Maybe Int
  fromPeano (EVar _ ["Zero","Nat","Data"])          = Just 0
  fromPeano (EApp (EVar _ ["Succ","Nat","Data"]) p) = fmap (+ 1) (fromPeano p)
  fromPeano _                                       = Nothing

collectBinders :: Term -> RDoc ann
collectBinders = go "\\" where
  go s (ELam x Nothing m)        = go (s <+> ppr x) m
  go s (ELam x (Just t) m)       = go (s <+> parens (ppr x <:> ppr t)) m
  go s (ETyLam x Nothing m)      = go (s <+> "@" <> ppre x) m
  go s (ETyLam x (Just k) m)     = go (s <+> parens ("@" <> ppre x <:> ppr k)) m
  go s (EPrLam p m)              = go (s <+> parens ("_" <:> ppr p)) m
  go s (EExTyLam x Nothing _ m)  = go (s <+> "@!" <> ppre x) m
  go s (EExTyLam x (Just k) _ m) = go (s <+> parens ("@!" <> ppre x <:> ppr k)) m
  go s (EExPrLam p m)            = go (s <+> parens ("!_" <:> ppr p)) m
  go s t                         = s <+> "." <+> ppr t

instance Printable EInfixToken where
  ppr :: EInfixToken -> RDoc ann
  ppr (Operator op) = ppr op
  ppr (Operand e)   = parens $ ppr e

instance Printable EOp where
    ppr ((Op i qn f)) = do pi <- asks printIndices
                           if pi
                             then ppre (stringFromQName qn) <> "@" <> ppre i
                             else ppre (stringFromQName qn)

instance Printable Binder where
  ppr (PatternVar s)         = ppre s
  ppr (PatternRecord fields) = "TODO"



instance Printable AppTerm where
  ppr (AType t) = "@" <> ppr t
  ppr (ATerm t) = ppr t

instance Printable Inst where
  ppr (TyArg t)  = "@" <> parens (ppr t)
  ppr (PrArg _)  = mempty
  ppr (TyPack t) = "@!" <> parens (ppr t)
  ppr (PrPack _) = mempty
  ppr (Unknown n (Goal (s, r))) =
    do  minst <- liftIO $ readIORef r
        case minst of
          Nothing -> ppre s
          Just is -> sep (punctuate "," (map ppr is))

instance Printable Term where
  -- Special case for Nat
  ppr t | Just n <- fromPeano t =  ppre (show n)
  ppr (EVar _ s) = ppr s
  ppr m@(ELam {}) = with 0 $ collectBinders m
  ppr m@(EExTyLam {}) = with 0 $ collectBinders m
  ppr m@(EExPrLam {}) = with 0 $ collectBinders m
  ppr m@(ETyLam {}) = with 0 $ collectBinders m
  ppr (EApp (EApp (EInst (EConst CConcat) _) e1) e2) =
    with 1 $ fillSep [at 2 (ppr e1), "++", ppr e2]
  ppr (EApp (EApp (EInst (EConst CBranch) _) e1) e2) =
    with 1 $ fillSep [at 2 (ppr e1), "|", ppr e2]
  ppr (EApp (EApp (EConst CStringCat) e1) e2) =
    with 1 $ fillSep [at 2 (ppr e1), "^", ppr e2]
  ppr (EApp (EApp (EConst CStringEq) e1) e2) =
    with 1 $ fillSep [at 2 (ppr e1), "~", ppr e2]
  -- resugar selection
  ppr (EApp (EApp (EInst (EVar _ ["sel","Base","Ro"]) is) obj) l) =
    ppr obj
        -- uncomment the next line to show the types sel is instantiated with
        -- <> brackets (sep (punctuate "," (map ppr is)))
        <> "."
        <> ppr l
  ppr (EApp m n) = with 4 $ fillSep [ppr m, at 5 (ppr n)]
  ppr (EInst m is) = with 4 $ ppr m <+> brackets (sep (punctuate "," (map pprI is))) where
    pprI (TyArg t)  = "@" <> parens (ppr t)
    pprI (PrArg _)  = mempty
    pprI (TyPack t) = "@!" <> parens (ppr t)
    pprI (PrPack _) = mempty
    pprI (Unknown n (Goal (s, r))) =
      do minst <- liftIO $ readIORef r
         case minst of
           Nothing -> ppre s
           Just is -> sep (punctuate "," (map pprI is))
  ppr (ESing t) = "#" <> at 4 (ppr t)
  ppr (ELabel Nothing l m) = with 3 (fillSep [ppr l <+> ":=", at 3 (ppr m)])
  ppr (ELabel (Just k) l m) = with 3 (fillSep [ppr l <+> ":=" <> ppr k, at 3 (ppr m)])
  ppr (EUnlabel Nothing m l) = with 3 (fillSep [ppr m <+> "/", at 3 (ppr l)])
  ppr (EUnlabel (Just k) m l) = with 3 (fillSep [ppr m <+> "/" <> ppr k, at 3 (ppr l)])
  ppr (EConst c) = name c where
    name CPrj       = "prj"
    name CConcat    = "(++)"
    name CInj       = "inj"
    name CBranch    = "(|)"
    name CFix       = "fix"
    name CStringCat = "(^)"
    name CStringEq  = "(~)"
    name CSyn       = "syn"
    name CAna       = "ana"
    name CFold      = "fold"
  ppr (ELet x m n) = with 0 $ nest 2 $ fillSep ["let" <+> ppr x <+> "=" <+> ppr m <+> "in", ppr n]
  ppr (ETyped e t) = with 1 (fillSep [ppr e <+> ":", ppr t])
  -- Not printing internals (yet)
  ppr (EPrLam _ m) = ppr m
  ppr (ECast m VEqRefl) = ppr m
  ppr (ECast m q) = parens (fillSep [ppr m <+> "<|", fromString (show q)])
  ppr (EStringLit s) = "\"" <> ppre s <> "\""
  ppr (EHole s) = "?" <> ppre s
  ppr (EInfix ops) = parens ("EInfix" <+> fillSep (map ppr ops))

instance Printable Evid where
  ppr _ = "<evid>"

pprTyDecl :: QName -> Ty -> RDoc ann
pprTyDecl x ty = fillSep [ppr x <+> ":", ppr ty]

pprTyping (x, ty, _, e) =
  vcat [fillSep [ppr x <+> ":", ppr ty], fillSep [ppr x <+> "=", ppr e]]

pprTypeError :: Error -> RDoc ann
pprTypeError te = vsep ctxts <> pure P.line <> indent 2 (pprErr te')
  where d <:> (ds, te) = (d : ds, te)
        contexts (ErrContextDefn d te)   = ("Whilst checking the definition of" <+> ppr d) <:> contexts te
        contexts (ErrContextType ty te)  = ("Whilst checking the type" <+> ppr ty) <:> contexts te
        contexts (ErrContextPred pr te)  = ("Whilst checking the predicate" <+> ppr pr) <:> contexts te
        contexts (ErrContextTerm t te)   = ("While checking the term" <+> ppr t) <:> contexts te
        contexts (ErrContextTyEq t u te) = vsep ["While comparing the types" , ppr t, "and" , ppr u] <:> contexts te
        contexts (ErrContextOther s te)  = ppre s <:> contexts te
        contexts te                      = ([], te)

        (ctxts, te') = contexts te

        pprErr (ErrTypeMismatch actual expected actual' expected') = vsep ["Actual type", ppr actual, "was expected to be", ppr expected, "specifically: ", ppr actual' <+> "~/~" <+> ppr expected']
        pprErr (ErrTypeMismatchFD p) = "Type mismatch in functional dependencies for" <+> ppr p
        pprErr (ErrTypeMismatchPred p t u) = vsep ["Type mismatch in functional dependencies for", ppr p, ppr t, "was expected to be", ppr u]
        pprErr (ErrKindMismatch k k') = vsep ["Actual kind" <+> ppr k, "was expected to be" <+> ppr k']
        pprErr (ErrNotEntailed errs) = vsep (map pprOne errs)
          where pprOne (p, qs) = vsep ["The predicate" <+> ppr p, hang 2 ("is not entailed by" <+> fillSep (punctuate "," (map ppr qs)))]
        pprErr (ErrUnboundTyVar v) = "Unbound type variable" <+> ppr v
        pprErr (ErrUnboundVar v) = "Unbound variable" <+> ppr v
        pprErr (ErrDuplicateDefinition v) = "Duplicate definition o" <+> ppr v
        pprErr (ErrTypeDesugaring t) = "Error in desugaring" <+> ppr t
        pprErr (ErrInfixDesugaring e exp) = vsep ["Infix resolution error", ppr e, "Error occured while desugaring expression " <+> hsep (map ppr exp)]
        pprErr (ErrPredUnsatisfiable p perr) =
          vsep ["The predicate" <+> ppr p <+> "is unsatisfiable:"
               , ppr perr ]
        pprErr (ErrOther s) = ppre s
        pprErr _            = mempty -- Context cases, should have been handled by contexts. Maybe split type?

instance Printable InfixDesugaringError where
  ppr :: InfixDesugaringError -> RDoc ann
  ppr (AmbiguousPrecedenceError op@(Op _ qn1 Nothing) _)     = "internal: Missing fixity for operator" <+> ppr op
  ppr (AmbiguousPrecedenceError  _ op@( (Op _ qn2 Nothing))) = "internal: Missing fixity for operator" <+> ppr op
  ppr (AmbiguousPrecedenceError op1@( (Op _ _ fix1)) op2@( (Op _ _ fix2)))
                                                             = vsep ["Could not resolve precedence between"
                                                                    , ppr op1 <+> "[" <> ppre (show fix1) <> "]"
                                                                    , "and"
                                                                    , ppr op2 <+> "[" <> ppre (show fix2) <> "]"
                                                                    ]
  ppr (IllegalApplyTypeToAny ty arg)                         = vsep ["Tried to illegally apply  explicit type argument ", ppr ty
                                                                    , "to expression", ppr arg
                                                                    , "Check your parentheses."]
  ppr (IllegalApplyOpToTypeUnary op ty)                      = vsep ["Tried to illegally apply term-level operator ", ppr op
                                                                    , "to explicit type argument", ppr ty
                                                                    , "Check your parentheses."]
  ppr (IllegalApplyOpToTypeBinary op arg1 arg2)              = vsep ["Tried to illegally apply term-level operator to a type in"
                                                                    , ppr op <+> ppr arg1 <+> ppr arg2
                                                                    , "Check your parentheses."]
  ppr (NotEnoughArguments op expected stack)                 = hsep ["Not enough arguments for ", ppr op
                                                                    , "expected", ppre expected, "but found", ppre (length stack)
                                                                    ] <> if not (null stack) then ":" <+> ppr (head stack) else ""
  ppr (OtherInfixResolutionError s)                          = ppre s


instance Printable UnsatisfiableError where
  ppr (LeqConcrete ys zs) =
    "Labels" <+> fillSep (punctuate "," (map (ppre . ('\'' :)) ys)) <+> "not found in" <+> fillSep (punctuate "," (map (ppre . ('\'' :)) zs))
  ppr (PlusConcrete zs) =
    "Overlapping labels: " <+> fillSep (punctuate "," (map (ppre . ('\'' :)) zs))

renderString :: RDoc ann -> String
renderString doc =
  unsafePerformIO $
  do d <- runReaderT doc (PO {level = 0, printKinds = False, printMaps = True, printInstantiations = True, printIndices = True})
     return (P.renderString (P.layoutPretty (P.LayoutOptions P.Unbounded) d))


renderPretty :: Printable a => a -> String
renderPretty = renderString . ppr
