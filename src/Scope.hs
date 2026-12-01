module Scope where

import Control.Monad.Except
import Control.Monad.Reader
import Control.Monad.State
import Data.Bifunctor
import Data.List
import Data.Maybe
import Errors
import Syntax

newtype ScopeM a = ScopeM { runScope :: ReaderT ([QName], [(QName, Maybe Fixity)]) (Except Error) a }
  deriving (Functor, Applicative, Monad, MonadReader ([QName], [(QName, Maybe Fixity)]), MonadError Error)

runScopeM :: ScopeM a -> Either Error a
runScopeM m = runExcept (runReaderT (runScope m) ([], []))

bindVars :: ([QName], [(QName, Maybe Fixity)]) -> ScopeM a -> ScopeM a
bindVars (tvs, vs) = local (bimap (reverse tvs ++) (reverse vs ++))

bindTyVar :: Name -> ScopeM a -> ScopeM a
bindTyVar tv = bindVars ([[tv, ""]], [])

bindVar :: String -> Maybe Fixity -> ScopeM a -> ScopeM a
bindVar v f   = bindVars ([], [([v, ""], f)])

bindGTyVar :: QName -> ScopeM a -> ScopeM a
bindGTyVar tv = bindVars ([tv], [])

bindGVar :: QName -> Maybe Fixity -> ScopeM a -> ScopeM a
bindGVar v f   = bindVars ([], [(v, f)])

lookFor :: QName -> QName -> Bool
lookFor [x] (y : ys) = x == y
lookFor xs ys        = xs == ys

tyvar :: QName -> ScopeM (Int, QName)
tyvar x = do names <- asks fst
             case findIndex (lookFor x) names of
               Nothing -> throwError (ErrUnboundTyVar x)
               Just i  -> return (i, names !! i)

var :: QName -> ScopeM (Term Parsed, Maybe Fixity)
var x = do names <- asks snd
           case finds names of
            [] -> throwError (ErrUnboundVar x)
            (([], i) : _) ->
              return (first (EVar i) (names !! i))
            ((xs, i) : _) ->
              do ls <- mapM (var . sing) xs
                 (sel, _) <- var ["sel", "Base", "Ro"]
                 return (foldl (\x l -> (EApp (EApp sel (fst x)) (fst l), snd x))
                               (first (EVar i) (names !! i))
                               (reverse ls))

  where splits = [splitAt n x | n <- [0..length x]]
        finds names = [(xs, i) | (xs, x) <- splits, i <- maybeToList (findIndex (lookFor x) (map fst names))]
        sing x = [x]

bindableTyVars :: Ty -> State [Name] ()
bindableTyVarsP :: Pred -> State [Name] ()

bindableTyVars (TVar _ [v])    =
  do vs <- get
     if v `elem` vs
     then return ()
     else put (v : vs)
bindableTyVars (TVar _ qn)     = return ()
bindableTyVars (TUnif {})      = return ()
bindableTyVars TFun            = return ()
bindableTyVars (TForall {})    = return ()
bindableTyVars (TThen p t)     = bindableTyVarsP p >> bindableTyVars t
bindableTyVars (TExists {})    = return ()
bindableTyVars (TExistsP p t)  = bindableTyVarsP p >> bindableTyVars t
bindableTyVars (TLam {})       = return ()
bindableTyVars (TApp t u)      = bindableTyVars t >> bindableTyVars u
bindableTyVars (TLab {})       = return ()
bindableTyVars (TSing t)       = bindableTyVars t
bindableTyVars (TLabeled l t)  = bindableTyVars l >> bindableTyVars t
bindableTyVars (TRow ts)       = mapM_ bindableTyVars ts
bindableTyVars (TConApp _ t)   = bindableTyVars t
bindableTyVars (TMap t)        = bindableTyVars t
bindableTyVars (TCompl z y)    = bindableTyVars z >> bindableTyVars y
bindableTyVars TString         = return ()
bindableTyVars (TInst is t)    = error "internal type constructor in scoping"
bindableTyVars (TMapApp t)     = bindableTyVars t
bindableTyVars (TPlus t u)     = bindableTyVars t >> bindableTyVars u
bindableTyVars (TConOrd _ _ t) = bindableTyVars t

bindableTyVarsP (PEq t u)     = bindableTyVars t >> bindableTyVars u
bindableTyVarsP (PLeq y z)    = bindableTyVars y >> bindableTyVars z
bindableTyVarsP (PPlus x y z) = mapM_ bindableTyVars [x, y, z]
bindableTyVarsP (PFold z)     = bindableTyVars z

bindable :: [Name] -> Ty -> [Name]
bindable vs t = take (length ws - length vs) ws
  where ws = execState (bindableTyVars t) vs

class HasVars t where
  scope :: t -> ScopeM t

instance HasVars t => HasVars [t] where
  scope = mapM scope

instance HasVars t => HasVars (Maybe t) where
  scope = mapM scope

instance HasVars Ty where
  scope (TVar _ x)        = uncurry TVar <$> tyvar x
  scope t@TUnif{}         = return t
    -- Scoping happens before any goals have been resolved, so I'm not going to
    -- track down the contents of the goal
  scope t@TFun            = return t
  scope t@(TForall {})    = implicitQuantifiers t
  scope (TThen p t)       = TThen <$> scope p <*> scope t
  scope (TExists x k t)   = TExists x k <$> bindTyVar x (scope t)
  scope (TExistsP p t)    = TExistsP <$> scope p <*> scope t
  scope (TLam x k t)      = TLam x k <$> bindTyVar x (scope t)
  scope (TApp t u)        = TApp <$> scope t <*> scope u
  scope t@TLab{}          = return t
  scope (TSing t)         = TSing <$> scope t
  scope (TLabeled l t)    = TLabeled <$> scope l <*> scope t
  scope (TRow ts)         = TRow <$> scope ts
  scope (TConApp k t)     = TConApp k <$> scope t
  scope (TMap t)          = TMap <$> scope t
  scope (TMapApp t)       = TMapApp <$> scope t
  scope (TCompl r0 r1)    = TCompl <$> scope r0 <*> scope r1
  scope TString           = return TString
  scope (TPlus t u)       = TPlus <$> scope t <*> scope u
  scope (TConOrd k rel t) = TConOrd k rel <$> scope t
  scope (TInst {})        = error "error: TInst appear in scoping"

implicitQuantifiers :: Ty -> ScopeM Ty
implicitQuantifiers t =
  do ws <- asks (map head . fst)
     let (bs, t') = forallBinders t
         xs = sort $ bindable (map fst bs ++ ws) t'
     t'' <- foldr bindTyVar (scope t') (map fst bs ++ xs)
     return (rebindForall (bs ++ [(x, Nothing) | x <- xs]) t'')

instance HasVars Pred where
  scope (PLeq y z)    = PLeq <$> scope y <*> scope z
  scope (PPlus x y z) = PPlus <$> scope x <*> scope y <*> scope z
  scope (PEq t u)     = PEq <$> scope t <*> scope u
  scope (PFold z)     = PFold <$> scope z

-- There's no `instance HasVars Evid` because evidence is all constructed during
-- type checking, and so starts with de Bruijn indices.

instance HasVars (Term Parsed) where
  scope (EVar _ x) = fst <$> var x
  scope (EConst c) = return (EConst c)

  scope (ELam (PatternVar x) t m) = ELam (PatternVar x) <$> traverse scope t <*> bindVar x Nothing (scope m)
  scope (ELam (PatternRecord _) t m) = error "scope: Record Pattern in lambda"
  scope (EApp t u) = EApp <$> scope t <*> scope u
  scope (ETyLam x k m) = ETyLam x k <$> bindTyVar x (scope m)
  scope (EExLam xs ps y mt m) = EExLam xs <$> scope ps <*> pure y <*> scope mt <*> foldr (bindTyVar . fst) (bindVar y Nothing (scope m)) xs
  scope (ESing t) = ESing <$> scope t
  scope (ELabel k l m) = ELabel k <$> scope l <*> scope m
  scope (EUnlabel k m l) = EUnlabel k <$> scope m <*> scope l
  scope (ELet (PatternVar x) m n) = ELet (PatternVar x) <$> scope m <*> bindVar x Nothing (scope n)
  scope (ELet (PatternRecord _) m n) = error "scope: Record Pattern in let"
  scope (ETyped m t) = ETyped <$> scope m <*> scope t
  scope (EInst m is) = EInst <$> scope m <*> mapM scopeI is where
    scopeI (TyArg t)     = TyArg <$> scope t
    scopeI (PrArg v)     = return (PrArg v)
    scopeI (TyPack t)    = TyPack <$> scope t
    scopeI (PrPack v)    = return (PrPack v)
    scopeI (Unknown n g) = return (Unknown n g)
  scope e@(EStringLit {}) = return e
  scope e@(EHole {}) = return e
  -- These shouldn't have been created yet
  scope EPrLam{} = error "scope: EPrLam"
  scope ECast{} = error "scope: ETyEqu"
  scope (EInfix s) = EInfix <$> scope s
instance HasVars (Decl Parsed) where
  scope (TmDecl x Nothing m fx) =
    (TmDecl x Nothing <$> withError (ErrContextTerm m) (scope m)) <*> pure fx
  scope (TmDecl x (Just t) m fx) =
    TmDecl x <$>
      withError (ErrContextType t) (Just <$> implicitQuantifiers t) <*>
      withError (ErrContextTerm m) (scope m) <*> pure fx
  scope (TyDecl x k t) =
    TyDecl x k <$>
      withError (ErrContextType t) (implicitQuantifiers t)

instance HasVars (EInfixToken Parsed) where
  scope (Operand e) = Operand <$> scope e
  scope explicitApp@(Operator (Op _ ["__Apply"] _)) = return explicitApp
  scope (Operator (Op _ qn _)) = do ~(EVar i qn', fx) <- var qn
                                    return $ Operator (Op i qn' fx)

instance HasVars (AppTerm Parsed) where
  scope :: AppTerm Parsed -> ScopeM (AppTerm Parsed)
  scope (ATerm tm) = ATerm <$> scope tm
  scope (AType ty) = AType <$> scope ty

scopeProg :: [Decl Parsed] -> ScopeM [Decl Parsed]
scopeProg []                        = return []
scopeProg (d@(TmDecl x _ _ f) : ds) = (:) <$> scope d <*> bindGVar x f (scopeProg ds)
scopeProg (d@(TyDecl x _ _) : ds)   = (:) <$> scope d <*> bindGTyVar x (scopeProg ds)


test1 =
  runScopeM $ scope @(Decl Parsed) $
  TmDecl ["id"] (Just (TApp (TApp TFun (TVar (-1) ["a"])) (TVar (-1) ["a"]))) (ELam (PatternVar "x") Nothing (EVar (-1) ["x"])) Nothing
