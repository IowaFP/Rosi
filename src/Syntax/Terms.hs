{-# LANGUAGE TypeFamilies #-}
module Syntax.Terms where

import Data.Generics hiding (Fixity (..), GT, TyCon)

import Syntax.Common
import Syntax.Types
import Data.List
import GHC.TypeLits (TypeError, ErrorMessage (Text))
import Data.Kind (Constraint)
import GHC.TypeError (ErrorMessage(ShowType, (:<>:)))

--------------------------------------------------------------------------------
-- Terms
--------------------------------------------------------------------------------

data Const =
    CPrj | CConcat | CInj | CBranch | CSyn | CAna | CFold | CFix | CStringCat | CStringEq
    deriving (Eq, Show, Typeable)
    -- TODO: can treat syn and ana as constants? is currently parse magic to insert identity function as default argument...
    -- TODO: can treat label and unlabel as constants with provided type argument?

type family HasInfix s :: Constraint where
  HasInfix Parsed = ()
  HasInfix DePatterned = ()
  HasInfix s = TypeError ('Text "Infix expressions not expected in compiler stage " ':<>: 'ShowType s)

type family HasPatterns s :: Constraint where
  HasPatterns Parsed = ()
  HasPatterns s = TypeError ('Text "Binding Patterns not expected in compiler stage " ':<>: 'ShowType s)

data Binder s where
  PatternVar :: String -> Binder s
  PatternRecord ::  HasPatterns s => [(String, Binder s)] -> Binder s

deriving instance (Show (Binder s))
deriving instance (Eq (Binder s))

data Stage = Parsed | DePatterned | DeOpped
  deriving (Eq, Show, Typeable)


data Term (s :: Stage) where
  EVar :: Int -> QName -> Term s
  ELam :: Binder s -> (Maybe Ty) -> Term s -> Term s
  EApp :: Term s -> Term s -> Term s
  ETyLam :: String -> (Maybe Kind) -> Term s -> Term s
  EPrLam :: Pred -> Term s -> Term s
  EExLam :: [(String, Maybe Kind)] ->
              [Pred] ->
              String ->
              (Maybe Ty) ->
              Term s ->
              Term s
  EInst :: Term s -> Insts -> Term s
  ESing :: Ty -> Term s
  ELabel :: (Maybe TyCon) -> Term s -> Term s -> Term s
  EUnlabel :: (Maybe TyCon) -> Term s -> Term s -> Term s
  EConst :: Const -> Term s
  EInfix :: (HasInfix s) => [EInfixToken s] -> Term s
  ELet :: Binder s -> Term s -> Term s -> Term s
  ECast :: Term s -> Evid -> Term s
  ETyped :: Term s -> Ty -> Term s
  EStringLit :: String -> Term s
  EHole :: String -> Term s
  deriving (Typeable)

deriving instance Eq (Term Parsed)
deriving instance Eq (Term DeOpped)

deriving instance Show (Term Parsed)
deriving instance Show (Term DeOpped)

data EInfixToken s = Operator EOp | Operand (AppTerm s)

deriving instance (Eq (EInfixToken Parsed))
deriving instance (Eq (EInfixToken DeOpped))

deriving instance (Show (EInfixToken Parsed))
deriving instance (Show (EInfixToken DeOpped))


instance Ord EOp where
  compare (Op _ _ (Just f1)) (Op _ _ (Just f2)) = compare f1 f2
  compare l r                                   = error $ "internal: tried to compare EInfixTokens which are not operators" ++ show l ++ ", " ++ show r

explicitApp :: EInfixToken s
explicitApp = Operator $ Op (-1) ["__Apply"] (Just (Fixity InfixL 10))

buildSel :: Term s -> Term s -> Term s
buildSel x = EApp (EApp (EVar (-1) (reverse ["Ro", "Base", "sel"])) x)

buildDeepSel  :: Term s -> [Term s] -> Term s
buildDeepSel = foldl buildSel

labelFromString :: String -> Term s
labelFromString = ESing . TLab


data EOp = Op Int QName (Maybe Fixity)
  deriving (Eq, Show)

data AppTerm s = AType Ty | ATerm (Term s)

deriving instance (Eq (AppTerm Parsed))
deriving instance (Eq (AppTerm DeOpped))

deriving instance (Show (AppTerm Parsed))
deriving instance (Show (AppTerm DeOpped))


hasHoles :: Term s -> Bool
hasHoles (EHole {})         = True
hasHoles (ELam _ _ e)       = hasHoles e
hasHoles (EApp f e)         = hasHoles f || hasHoles e
hasHoles (ETyLam _ _ e)     = hasHoles e
hasHoles (EPrLam _ e)       = hasHoles e
hasHoles (EExLam _ _ _ _ e) = hasHoles e
hasHoles (EInst e _)        = hasHoles e
hasHoles (ELabel _ l e)     = hasHoles l || hasHoles e
hasHoles (EUnlabel _ e l)   = hasHoles e || hasHoles l
hasHoles (ELet _ e f)       = hasHoles e || hasHoles f
hasHoles (ECast e _)        = hasHoles e
hasHoles (ETyped e _)       = hasHoles e
hasHoles _                  = False -- covers: EVar, ESing, EConst

--------------------------------------------------------------------------------
-- Programs
--------------------------------------------------------------------------------

newtype Program s = Prog ([String], [Decl s])

deriving instance (Eq (Program Parsed))
deriving instance (Eq (Program DeOpped))

deriving instance (Show (Program Parsed))
deriving instance (Show (Program DeOpped))


data Decl s = TyDecl QName Kind Ty | TmDecl QName (Maybe Ty) (Term s) (Maybe Fixity)

deriving instance (Eq (Decl Parsed))
deriving instance (Eq (Decl DeOpped))


deriving instance (Show (Decl Parsed))
deriving instance (Show (Decl DeOpped))


data Stage' = Pre | Post

data Term' (s :: Stage') where
  VarP :: String -> Term' Pre
  Var  :: Int -> Term' Post
  LamP :: String -> Term' Pre -> Term' Pre
  Lam  :: Term' Post -> Term' Post
  App  :: Term' s -> Term' s -> Term' s

deBruijn :: Term' Pre -> Maybe (Term' Post)
deBruijn = go [] where
  go :: [String] -> Term' Pre -> Maybe (Term' Post)
  go h (VarP s)   = Var <$> elemIndex s h
  go h (LamP s m) = Lam <$> go (s : h) m
  go h (App m n)  = App <$> go h m <*> go h n

  