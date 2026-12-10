{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
module Syntax.Terms where

import Data.Generics hiding (Fixity (..), GT, TyCon, Generic)

import Syntax.Common
import Syntax.Types
import Data.List
import Unsafe.Coerce (unsafeCoerce)
import GHC.TypeLits (Symbol)

--------------------------------------------------------------------------------
-- Terms
--------------------------------------------------------------------------------

data Const =
    CPrj | CConcat | CInj | CBranch | CSyn | CAna | CFold | CFix | CStringCat | CStringEq
    deriving (Eq, Show, Typeable)
    -- TODO: can treat syn and ana as constants? is currently parse magic to insert identity function as default argument...
    -- TODO: can treat label and unlabel as constants with provided type argument?

data Stage = Parsed | DePatterned | DeOpped | Checked
  deriving (Eq, Show, Typeable)

type family AllowedFeatures (s :: Stage) :: [Symbol] where
  AllowedFeatures Parsed = '["InfixOps", "RecordPatterns"]
  AllowedFeatures DePatterned = '["InfixOps"]
  AllowedFeatures DeOpped = '[]
  AllowedFeatures Checked = '["PrLams", "Casts"]
  AllowedFeatures s = '[]

type family HasFeature c s :: Bool where
  HasFeature c s = Elem c (AllowedFeatures s)

type family Elem (x :: k) (xs :: [k]) :: Bool where
  Elem x (x ': xs) = True
  Elem x (y ': xs) = Elem x xs
  Elem x '[]       = False

data Binder s where
  PatternVar :: String -> Binder s
  PatternRecord :: HasFeature "RecordPatterns" s ~ True => [(String, Binder s)] -> Binder s

deriving instance (Show (Binder s))
deriving instance (Eq (Binder s))
deriving instance (Typeable (Binder s))

data Term (s :: Stage) where
  EVar :: Int -> QName -> Term s
  ELam :: Binder s -> (Maybe Ty) -> Term s -> Term s
  EApp :: Term s -> Term s -> Term s
  ETyLam :: String -> (Maybe Kind) -> Term s -> Term s
  EPrLam :: HasFeature "PrLams" s ~ True => Pred -> Term s -> Term s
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
  EInfix :: HasFeature "InfixOps" s ~ True => [EInfixToken s] -> Term s
  ELet :: Binder s -> Term s -> Term s -> Term s
  ECast :: HasFeature "Casts" s ~ True => Term s -> Evid -> Term s
  ETyped :: Term s -> Ty -> Term s
  EStringLit :: String -> Term s
  EHole :: String -> Term s
  deriving (Typeable)

t :: Pred -> Term Parsed -> Term Parsed
t p t' = EInfix []

-- Type-level subset
class Subset (sub :: [k]) (sup :: [k])
instance Subset '[] sup
instance (Elem x sup ~ True, Subset xs sup) => Subset (x ': xs) sup

type family CanCoerceStage (s :: Stage) (s' :: Stage) where
  CanCoerceStage s s' = Subset (AllowedFeatures s) (AllowedFeatures s')

coerceStage :: CanCoerceStage s s' => t s -> t s'
coerceStage = unsafeCoerce

deriving instance Eq (Term Parsed)
deriving instance Eq (Term DeOpped)
deriving instance Eq (Term DePatterned)
deriving instance Eq (Term Checked)

deriving instance Show (Term Parsed)
deriving instance Show (Term DePatterned)
deriving instance Show (Term DeOpped)
deriving instance Show (Term Checked)

data EInfixToken s = Operator EOp | Operand (AppTerm s)

deriving instance Eq (EInfixToken Parsed)
deriving instance Eq (EInfixToken DePatterned)
deriving instance Eq (EInfixToken DeOpped)
deriving instance Eq (EInfixToken Checked)

deriving instance Show (EInfixToken Parsed)
deriving instance Show (EInfixToken DePatterned)
deriving instance Show (EInfixToken DeOpped)
deriving instance Show (EInfixToken Checked)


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
  deriving (Eq, Show, Typeable, Data)

data AppTerm s = AType Ty | ATerm (Term s)

deriving instance (Eq (AppTerm Parsed))
deriving instance (Eq (AppTerm DeOpped))
deriving instance (Eq (AppTerm DePatterned))
deriving instance (Eq (AppTerm Checked))

deriving instance (Show (AppTerm Parsed))
deriving instance (Show (AppTerm DeOpped))
deriving instance Show (AppTerm DePatterned)
deriving instance Show (AppTerm Checked)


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

