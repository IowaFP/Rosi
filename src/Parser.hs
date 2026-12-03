{-# LANGUAGE DeriveDataTypeable #-}
{- HLINT ignore "Fuse foldr/map" -}
module Parser where

import Prelude                    hiding (pi)

import Syntax                     hiding (label)


import Control.Monad              (when)
import Control.Monad.Reader
import Control.Monad.State

import Data.Data                  hiding (Fixity, Infix, Prefix)
import Data.IORef                 (newIORef)
import Data.List                  (intercalate, intersperse, singleton)
import Data.List.NonEmpty         (fromList)
import Data.Maybe
import Data.Void                  (Void)
import System.Exit                (exitFailure)
import System.IO                  (hPutStrLn, stderr)

import Data.Char                  (isAlphaNum)
import Data.Functor               (void, ($>))
import Text.Megaparsec            hiding (State, label)

import Text.Megaparsec.Char
import Text.Megaparsec.Char.Lexer qualified as P

-------------------------------------------------------------------------------
-- Reserved symbols

typeK , labK :: Parser String
typeK     = symbol "*"      <|> symbol "⋆"
labK      = symbol "L"

forAll, exists :: Parser ()
forAll    = keyword "forall" <|> void (symbol "∀" )
exists    = keyword "exists" <|> void (symbol "∃")

pi, sigma, mu :: Parser String
pi        = string "Pi"     <|> string "Π"
sigma     = string "Sigma"  <|> string "Σ"
mu        = symbol "Mu"     <|> symbol "μ"

arrow, fatArrow :: Parser String
arrow     = symbol "->"     <|> symbol "→"
fatArrow  = symbol "=>"     <|> symbol "⇒"

labels, compl , mapOp :: Parser String
labels    = symbol ":="     <|> symbol "▹"
compl     = symbol "-"      <|> symbol "\\" <|> symbol "∖"
mapOp     = symbol "*"      <|> symbol "$"

lambda :: Parser String
lambda    = symbol "\\"     <|> symbol "λ"

-- TODO:
-- - Explicit map operator $
-- - more unicode identifiers e.g. α, τ, υ



--------------------------------------------------------------------------------
-- Combinators I miss from Parsec

terminal p = p <* eof

chainr1 :: Parser a -> Parser (a -> a -> a) -> Parser a
chainr1 p op =
  do lhs <- p
     rhss <- many (do f <- op
                      rhs <- p
                      return (f, rhs))
     return (down lhs rhss)
  where down lhs []                 = lhs
        down lhs ((op, rhs) : rhss) = op lhs (down rhs rhss)

chainl1 :: Parser a -> Parser (a -> a -> a) -> Parser a
chainl1 p op =
  do lhs <- p
     rhss <- many (do f <- op
                      rhs <- p
                      return (f, rhs))
     return (down lhs rhss)
  where down lhs []                 = lhs
        down lhs ((op, rhs) : rhss) = down (op lhs rhs) rhss

ps :: Show t => Parser t -> String -> IO ()
ps p s = putStrLn $ either errorBundlePretty show $ evalState (runParserT p "" s) []

--------------------------------------------------------------------------------

type Parser = ParsecT Void String (State [(Ordering, Pos)])

pushIndent :: Ordering -> Pos -> Parser ()
pushIndent o n = lift (modify ((o, n) :))

popIndent :: Parser ()
popIndent = lift (modify tail)

theIndent :: Parser (Maybe (Ordering, Pos))
theIndent =
  do is <- lift get
     case is of
       []    -> return Nothing
       i : _ -> return (Just i)

guardIndent :: Parser a -> Parser a
guardIndent p =
  do indent <- theIndent
     case indent of
       Nothing -> p
       Just (ord, goal) ->
         do here <- P.indentLevel
            when (compare here goal /= ord) (P.incorrectIndent ord goal here)
            p

item :: Parser a -> (a -> Parser b) -> Parser b
item p q =
  do here <- P.indentLevel
     x <- p
     pushIndent GT here
     q x <* popIndent

at goal p =
  do here <- P.indentLevel
     when (here /= goal) (P.incorrectIndent EQ goal here)
     p

block :: Parser a -> Parser [a]
block p =
  do here <- P.indentLevel
     pushIndent EQ here
     many p <* popIndent

{-------------------------------------------------------------------------------

Binder Parsedhould be provided in *source* order. That is, if you have


     x y z. M

The binder list should be provided as ["x", "y", "z"]

-------------------------------------------------------------------------------}

--------------------------------------------------------------------------------
-- Lexer, Megaparsec style

whitespace :: Parser ()
whitespace = P.space space1 (P.skipLineComment "--") (P.skipBlockCommentNested "{-" "-}")

--------------------------------------------------------------------------------
-- Shorthand

lexeme p    = guardIndent p <* whitespace

symbol      = lexeme . string

keyword :: String -> Parser ()
keyword s  = lexeme (try (string s *> notFollowedBy (alphaNumChar <|> char '\'' <|> char '_')))

constants :: [(String, Const)]
constants = [("prj", CPrj),
             ("inj", CInj),
             ("(++)", CConcat),
             ("(|)", CBranch),
             ("syn", CSyn),
             ("ana", CAna),
             ("fold", CFold),
             ("fix", CFix),
             ("(^)", CStringCat),
             ("(~)", CStringEq)
            ]

constant :: Parser Const
constant =  fromKeyMap constants


fixityKeywords :: [(String, FixityKind)]
fixityKeywords = [("infixl",   InfixL),
                  ("infixr",   InfixR),
                  ("infix",     Infix),
                  ("prefix",   Prefix),
                  ("postfix", Postfix)
                 ]

fixityKeyword :: Parser FixityKind
fixityKeyword = fromKeyMap fixityKeywords

fromKeyMap :: [(String, a)] -> Parser a
fromKeyMap keyMap = choice [k <$ keyword s | (s, k) <- keyMap]

syntaxKeywords = ["let", "in", "forall", "import", "where"]

reservedWords = syntaxKeywords ++ map fst fixityKeywords ++ map fst constants

reservedOps = [":", "++", "|", "^", "~", "@", "\\", ":=", "=", "->", "#", ".", ":/", "→", "⇒", "▹", "∀" ]

reservedLetters = ['λ']

namespace :: Parser String
namespace = (:) <$> upperChar <*> many alphaNumChar <* char '.'

-- a name, used for top-level bindings, let-variables, lambda arguments, etc.

identifier :: ParsecT Void String (State [(Ordering, Pos)]) String
identifier  =
  do s <- (:) <$> letterChar <*> many identChar
     if s `elem` reservedWords
     then unexpected $ Label (fromList "reserved word")
     else return s
  where keywords = ["let", "in", "forall", "exists", "where"]

-- label literal

lidentifier :: Parser String
lidentifier =
  char '\'' >> some identChar

-- qualified identifier, can start with a path made of namespaces
qidentifier  = do xs <- many (try namespace)
                  x <- termIdentifier
                  return (x:reverse xs)

isIdentChar c =  isAlphaNum c && c `notElem` reservedLetters || c == '\'' || c == '_'

identChar :: Parser Char
identChar = satisfy isIdentChar

-- we support all operator chars supported by Idris 2 ( ":+-*\\/=.?|&><!@$%^~#" )
-- See (https://idris2.readthedocs.io/en/latest/tutorial/typesfuns.html#data-types)
operatorChars :: String
operatorChars = ":+-*\\/=.?|&><!@$%^~#"

isOperatorChar = (`elem` operatorChars)
-- alternate operator char predicate based on the `isSymbol` class. May be more trouble than it's worth.
-- isOperatorChar c = isSymbol c || c `elem` "-*\\/?&!%") && c /= '`'

operatorChar :: Parser Char
operatorChar = satisfy isOperatorChar

customOperator :: Parser String
customOperator =
  do
    s <- takeWhile1P (Just "operator char") isOperatorChar

    if s `elem` reservedOps
      then unexpected $ Label (fromList "reserved operator")
      else return s


immediateParens = between (char '(') (char ')')
immediateBackticks = between (char '`') (char '`')
parens      = between (symbol "(") (symbol ")")
angles :: ParsecT Void String (State [(Ordering, Pos)]) a -> ParsecT Void String (State [(Ordering, Pos)]) a

angles      = between (symbol "<") (symbol ">")
brackets    = between (symbol "[") (symbol "]")
braces      = between (symbol "{") (symbol "}")
semi        = symbol ";"
comma       = symbol ","
colon       = symbol ":"
dot         = symbol "."
semiSep     = flip sepBy semi
semiSep1    = flip sepBy1 semi
commaSep    = flip sepBy comma
commaSep1   = flip sepBy1 comma

number      = P.decimal
stringLit   = lexeme (char '"' >> manyTill P.charLiteral (char '"'))

surroundedOp          = immediateParens customOperator

surroundedQIdentifier = immediateBackticks qidentifier
surroundedIdentifier :: ParsecT Void String (State [(Ordering, Pos)]) String
surroundedIdentifier  = immediateBackticks identifier

termIdentifier = try surroundedOp <|> identifier


-------------------------------------------------------------------------------
-- Parser

kind :: Parser Kind
kind = chainr1 akind (arrow >> return KFun) where
  akind =  choice [ typeK >> return KType
                  , labK >> return KLabel
                  , parens kind
                  , do symbol "R"
                       KRow <$> brackets kind ]

typeLamBinders :: Parser [(String, Maybe Kind)]
typeLamBinders =
  choice
    [ singleton . (, Nothing) <$> lexeme identifier
    , parens $ do xs <- some (lexeme identifier)
                  k <- colon >> kind
                  return (map (, Just k) xs) ]

ty :: Parser Ty
ty = do pfs <- many prefix
        ty <- thenTy
        return (foldr ($) ty pfs) where

  quantBinders :: Parser [(String, Maybe Kind)]
  quantBinders =
    do xs <- some (lexeme identifier)
       m <- optional $ colon >> kind
       return (map (, m) xs)

  prefix :: Parser (Ty -> Ty)
  prefix = choice
             [ do lambda
                  bs <- some typeLamBinders
                  dot
                  return (foldr (\(v, k) f -> TLam v k . f) id (concat bs))
             , do forAll
                  bs <- commaSep1 quantBinders
                  dot
                  return (foldr (\(v, k) f -> TForall v k . f) id (concat bs))
             , do exists
                  bs <- commaSep quantBinders
                  dot
                  return (foldr (\(v, k) f -> TExists v k . f) flipThens (concat bs)) ]
    where flipThens (TThen p t) = TExistsP p (flipThens t)
          flipThens t           = t

  thenTy :: Parser Ty
  thenTy = scan where
    scan :: Parser Ty
    scan = tyOrP >>= rest

    rest (Right t) = return t
    rest (Left ps)  = do fatArrow
                         t <- scan
                         return (foldr TThen t ps)
                    <|>
                      unexpected (Label $ fromList "predicate")

tyOrP :: Parser (Either [Pred] Ty)
tyOrP = Left <$> try (commaSep1 pr) <|> Right <$> arrTy

arrTy :: Parser Ty
arrTy = chainr1 labTy (arrow >> return (TApp . TApp TFun))

labTy :: Parser Ty
labTy =
  do t <- minusTy
     choice
       [ do labels
            TLabeled t <$> ty
       , return t ]


  -- chainr1 minusTy (symbol ":=" *> return TLabeled)

minusTy :: Parser Ty
minusTy =
    chainl1 (apps <$> some mapType)
            (choice [ lexeme (try (compl <* notFollowedBy (char '>'))) $> TCompl  -- wtf is this?
                    , symbol "+" $> TPlus
                    ])

apps :: [Ty] -> Ty
apps = foldl1 TApp

mapType :: Parser Ty
mapType =
  do t <- atype
     us <- many mapOp
     return (foldr (const TMap) t us)

labeledTy =
  do ls <- some atype
     labels
     u <- ty
     return [TLabeled l u | l <- ls]

maybeTypeAnnotation = optional (colon >> ty)

tcon = choice [ ordered pi Pi
              , ordered sigma Sigma
              , mu >> return (TConApp (Mu Unexpanded)) ] where
  ordered p k =
    lexeme $
    do p
       choice
         [ try (char '<') >> return (TConOrd k Leq)
         , try (char '>') >> return (TConOrd k Geq)
         , return (TConApp k) ]

atype :: Parser Ty
atype = choice [ TLab <$> lexeme lidentifier
               , TSing <$> (char '#' >> atype)
               , tcon <*> atype
               , TRow <$> braces (concat <$> commaSep labeledTy)
               , TString <$ keyword "String"
               , TVar (-1) <$> lexeme qidentifier
               , do ts <- parens (commaSep ty)
                    return $ case ts of
                      []  -> TConApp Pi (TRow [])
                      [t] -> t
                      ts  -> TConApp Pi (TRow [TLabeled (TLab (show n)) t | n <- [1..] | t <- ts])]

pr :: Parser Pred
pr = choice [ do keyword "Fold"
                 PFold <$> arrTy
            , do t <- arrTy
                 choice
                   [ do keyword "<"
                        PLeq t <$> arrTy
                  , do keyword "~"
                       u <- arrTy
                       return $ case t of
                         TPlus x y -> PPlus x y u
                         _         -> PEq t u ] ]

-- We need a random precedence table here.  Let's try:
--
--     ++ ?
--     := /

existentialBinder :: Parser ([(String, Maybe Kind)], String, Maybe Ty)
existentialBinder =
  do xs <- concat <$> many existentialTyVars
     y  <- lexeme identifier
     t  <- maybeTypeAnnotation
     return (xs, y, t)
  where
    existentialTyVars =
      choice
        [ singleton . (, Nothing) <$> lexeme (string "@!" >> identifier)
        , parens $ do xs <- some (lexeme (string "@!" >> identifier))
                      k  <- colon >> kind
                      return (map (, Just k) xs)
        ]

fieldBinder :: Parser (String, Binder Parsed)
fieldBinder =
    do l <- lexeme lidentifier
       lexeme (void labels)
       innerPattern <- bindingPattern
       return (l, innerPattern)


bindingPattern :: Parser (Binder Parsed)
bindingPattern = choice [ PatternVar <$> try (lexeme termIdentifier)
                                              , PatternRecord <$> try (parens (commaSep fieldBinder))
                                              ]

termLamBinders :: Parser [Term Parsed -> Term Parsed]
termLamBinders =
  choice
    [ singleton . flip ELam Nothing . PatternVar <$> try (lexeme termIdentifier)
    , singleton . flip ETyLam Nothing <$> lexeme (char '@' >> identifier)
    , try $
      parens $ do xs <- some (try (lexeme termIdentifier))
                  t <- colon >> ty
                  return (map (flip ELam (Just t) . PatternVar) xs)

    , try $
      parens $ do xs <- some (lexeme (char '@' >> identifier))
                  t <- colon >> kind
                  return (map (`ETyLam` Just t) xs)
    , try $ parens $ do (xs, y, t) <- existentialBinder
                        return [EExLam xs [] y t]
    , map (`ELam` Nothing) <$> try (some bindingPattern)
    ]


var :: String -> Term Parsed
var s = EVar (-1) [s]

term :: Parser (Term Parsed)
term = prefixes typedTerm where

  prefix :: Parser (Term Parsed -> Term Parsed)
  prefix = do lambda
              bs <- some termLamBinders
              dot
              return (foldr1 (.) (concat bs))
         <|>
           do symbol "let"
              x <- lexeme bindingPattern
              mty <- maybeTypeAnnotation
              symbol "="
              t <- term
              symbol "in"
              let t' = maybe t (ETyped t) mty
              return (ELet x t')

  prefixes :: Parser (Term Parsed) -> Parser (Term Parsed)
  prefixes rest =
    do mp <- optional (try prefix)
       case mp of
         Nothing -> rest
         Just f  -> f <$> prefixes rest

  op :: String -> Parser a -> Parser a
  op s k = symbol s >> k

  typedTerm :: Parser (Term Parsed)
  typedTerm =
    do t <- branchTerm
       maybe t (ETyped t) <$> optional (symbol ":" >> ty)

  ebinary :: Const -> Parser (Term Parsed -> Term Parsed -> Term Parsed)
  ebinary k = return (EApp . EApp (EConst k))

  branchTerm = chainl1 caseTerm $ choice [op "++" (ebinary CConcat) , op "|" (ebinary CBranch)]

  caseTerm =
    try (do k <- caseHead
            p <- pattern
            arrow
            buildCase k p <$> caseTerm)
    <|> do try (symbol "otherwise" >> arrow)
           EApp (EVar (-1) (reverse ["Ro", "Base", "otherwise"])) <$> caseTerm
    <|> composeTerm
    where
    caseHead = choice [ labelFromString <$> lidentifier
                      , EVar (-1) <$> qidentifier ]
                      <* symbol ":"
    pattern =
         choice [ try $ ELam <$> bindingPattern <*> maybeTypeAnnotation
                , try $
                    parens $ do x <- lexeme termIdentifier
                                t <- colon >> ty
                                return (ELam (PatternVar x) (Just t))

                , parens $
                  do (xs, y, mty) <- lexeme existentialBinder
                     return (EExLam xs [] y mty) ]

    -- case ,k (\,x. ,t)
    buildCase k lam t =
      EApp
        (EApp (EVar (-1) (reverse ["Ro", "Base", "case"]))
              k)
        (lam t)

  -- ELam "x" Nothing (EApp e1 (EApp e2 (EVar 0 ["x"])))
  o :: (Term Parsed)
  o = ELam (PatternVar "f") Nothing
     (ELam (PatternVar "g") Nothing
     (ELam (PatternVar "x") Nothing
       (EApp (EVar (-1) ["f"])
         (EApp (EVar (-1) ["g"]) (EVar (-1) ["x"])))))

  composeTerm :: Parser (Term Parsed)
  composeTerm = chainr1 labTerm (op "." (return (EApp . EApp o)))

  labTerm :: Parser (Term Parsed)
  labTerm =
    do t <- stringEqTerm
       choice
         [ do labels
              ELabel Nothing t <$> term
         , do symbol ":/"
              EUnlabel Nothing t <$> stringEqTerm
         , return t ]

  stringEqTerm = chainl1 catTerm $ op "~" (ebinary CStringEq)

  catTerm = chainl1 infixExpr $ op "^" (ebinary CStringCat)

  infixExpr =  eliminateTrivial . EInfix . concat =<< some (try appTerm <|> try ((singleton . Operator) . flip (Op (-1)) Nothing <$> lexeme (try (singleton <$> customOperator) <|> surroundedQIdentifier)))
    where
          -- Not everything needs to be an EInfix.
          eliminateTrivial (EInfix [Operand (ATerm tm)]) = return tm
          eliminateTrivial (EInfix [Operand (AType ty)]) = fail $ "Found only explicit type" ++ show ty ++ "where a term should be"
          eliminateTrivial                     e         = return e

appTerm :: Parser [EInfixToken Parsed]
appTerm = do (t:ts) <- some (AType <$> (char '@' >> atype) <|> ATerm <$> aterm)
             return . intersperse explicitApp . map Operand $ (t:ts) where

  goal s = Goal . (s,) <$> newIORef Nothing

  ctor = do x <- choice [ labelFromString <$> lidentifier
                        , EVar (-1) <$> qidentifier ]
            char ':'
            notFollowedBy operatorChar
            return (EApp (EVar (-1) (reverse ["Ro", "Base", "con"])) x)

  sing x = [x]

  selection =
    do x <- choice [ EVar (-1) <$> try qidentifier
                   , EVar (-1) . singleton <$> termIdentifier
                   ]
       xs <- many $ do char '.'
                       choice [ labelFromString <$> lidentifier
                              , EVar (-1) . sing <$> identifier]
       return (foldl buildSel x xs)

  stor =
    do xs <- some $ do char '.'
                       choice [ labelFromString <$> lidentifier
                              , EVar (-1) . sing <$> identifier]
       return (ELam (PatternVar "$x") Nothing (foldl buildSel (EVar (-1) ["$x"]) xs))

  aterm :: Parser (Term Parsed)
  aterm = choice [ EConst <$> constant
                 , try (lexeme ctor)
                 , try (lexeme selection)
                 , try (lexeme stor)
                 , lexeme $ do char '?'
                               name <- many identChar
                               return (EHole name)
                 , labelFromString <$> lexeme lidentifier
                 , EVar (-1) <$> try (lexeme qidentifier)
                 , ESing <$> (char '#' >> atype)
                 , buildNumber <$> lexeme number
                 , EStringLit <$> stringLit
                 , do symbol "("
                      t <- do ts <- commaSep term
                              case (ts, map labeledTerm ts) of
                                 ([], _)       -> return (EVar (-1) (reverse ["Ro", "Base", "tt"]))
                                 ([t], _)      -> return t
                                 (t : ts, mts)
                                   | Just (t : ts) <- sequence mts
                                               -> return (catAll t ts)
                                   | all isNothing mts
                                               -> return (catAll (labelRecord "1" t) [labelRecord (show i) t | i <- [2..] | t <- ts])
                                   | otherwise -> unexpected $ Label (fromList "unlabeled term")
                      guardIndent (string ")")
                      s <- optional stor
                      whitespace
                      return $ maybe t (`EApp` t) s
                 ]

  labeledTerm :: Term Parsed -> Maybe (Term Parsed)
  labeledTerm t@(ELabel {}) = Just t
  labeledTerm _             = Nothing

  buildNumber :: Int -> Term Parsed
  buildNumber 0 = EVar (-1) (reverse ["Data", "Nat", "Zero"])
  buildNumber n = EApp (EVar (-1) (reverse ["Data", "Nat", "Succ"])) (buildNumber (n - 1))

  catAll = foldl (EApp . EApp (EConst CConcat))

  labelRecord :: String -> Term Parsed -> Term Parsed
  labelRecord s = ELabel Nothing (ESing (TLab s))

data TL s where
  KindSig :: Kind -> TL s
  TypeDef :: Ty -> TL s
  TypeSig :: Ty -> TL s
  TermDef :: (Term s) -> TL s
  ImportTL :: [String] -> TL s
  FixityDecl :: Fixity -> TL s
  deriving (Typeable)

deriving instance (Eq (TL Parsed))
deriving instance (Eq (TL DeOpped))

deriving instance (Show (TL Parsed))
deriving instance (Show (TL DeOpped))


data LHS = TypeLHS String | TermLHS String | ImportLHS | FixityLHS FixityKind
  deriving (Show)

topLevel :: Parser (String, TL Parsed)
topLevel = item lhs body where
  lhs = choice
          [ ImportLHS <$ keyword "import"
          , TypeLHS <$> lexeme typeIdentifier
          , TermLHS <$> try (lexeme termIdentifier)
          , FixityLHS <$> lexeme fixityKeyword
          ]
  -- You would imagine that I could write `symbol "type" *> identifier` here.
  -- You would be wrong, because `identifier` is defined in terms of `lexeme`,
  -- which will check the indentation level, but we are looking for entries at
  -- *exactly* the start of the current block.
  --
  -- Maybe this points to a more cunning behavior for lexeme: that having
  -- checked the indentation *once*, nested calls should not check it further.

  typeIdentifier = keyword "type" *> ((:) <$> letterChar <*> many identChar)
  body ImportLHS   = ("",) . ImportTL <$> commaSep (lexeme (some (alphaNumChar <|> char '.')))
  body (TypeLHS x) =
    choice
      [ colon *> ((x,) . KindSig <$> kind)
      , do bs <- many typeLamBinders
           let binders = foldr ((.) . uncurry TLam) id (concat bs)
           symbol "=" *> ((x,) . TypeDef . binders <$> ty) ]
  body (TermLHS x) = termRHS x
  body (FixityLHS fx) = do lvl <- lexeme number
                           name <- lexeme (try customOperator <|> surroundedIdentifier)
                           return (name, FixityDecl (Fixity fx lvl))

  termRHS x =
    choice
      [ colon *> ((x,) . TypeSig <$> ty)
      , do bs <- many termLamBinders
           let binders = foldr (.) id (concat bs)
           m <- symbol "=" *> term
           whereBlock <- optional $
             do keyword "where"
                Prog (_, locals) <- defns [] =<< block (item (lexeme termIdentifier) termRHS)
                return $ foldr ((.) . wrapBinder) id locals
           case whereBlock of
             Nothing -> return (x, TermDef (binders m))
             Just f  -> return (x, TermDef (binders $ f m)) ]

  wrapBinder (TmDecl (x : _) mty m _)
    | Just ty <- mty = ELet (PatternVar x) (ETyped m ty)
    | otherwise      = ELet (PatternVar x) m
  wrapBinder _ = id

prog :: [String] -> Parser (Program Parsed)
prog moduleNames = whitespace >> block topLevel >>= defns moduleNames

defns :: MonadFail m => [String] -> [(String, TL Parsed)] -> m (Program Parsed)
defns moduleNames tls
  | not (null unmatchedTypeSigs) = fail $ "definitions of " ++ intercalate ", " unmatchedTypeSigs ++ " lack bodies"
  | not (null unmatchedTypeDefs) = fail $ "definitions of types " ++ intercalate ", " unmatchedTypeDefs ++ " lack kind signatures"
  | not (null unmatchedKindSigs) = fail $ "definitions of types " ++ intercalate ", " unmatchedKindSigs ++ " lack bodies"
  | not (null unmatchedFixDecls) = fail $ moduleName ++ " contains fixity declaration(s) for [ " ++ intercalate ", " unmatchedFixDecls ++ " ] without definition(s) in the same module."
  | otherwise =
    do ds <- mapM mkDecl names
       let
       return (Prog (concat imports, ds))
  where -- TODO: Why would not we *not* traverse this list four times?
        termDefs = [(x, t) | (x, TermDef t) <- tls]
        typeSigs = [(x, t) | (x, TypeSig t) <- tls]
        typeDefs = [(x, t) | (x, TypeDef t) <- tls]
        kindSigs = [(x, t) | (x, KindSig t) <- tls]

        -- hey, why not five times?
        -- Get the fixity declarations for each name.
        fixDecls = [(x, fixity) | (x, FixityDecl fixity) <- tls]

        imports  = [names | (_, ImportTL names) <- tls]


        names = go [] tls where
          go seen [] = []
          go seen (("", _) : tls) =
            go seen tls
          -- skip fixity declarations so we don't get scope errors later.
          go seen ((x, FixityDecl _) : tls) = go seen tls
          go seen ((x, _) : tls)
            | x `elem` seen = go seen tls
            | otherwise = x : go (x : seen) tls

        -- unmatchedTermDefs = filter (`notElem` map fst typeSigs) (map fst termDefs)
        unmatchedTypeSigs = filter (`notElem` map fst termDefs) (map fst typeSigs)
        unmatchedTypeDefs = filter (`notElem` map fst kindSigs) (map fst typeDefs)
        unmatchedKindSigs = filter (`notElem` map fst typeDefs) (map fst kindSigs)
        unmatchedFixDecls = filter (`notElem` map fst termDefs) (map fst fixDecls)

        lookups x = map snd . filter ((x ==) . fst)
        mkDecl x =
          do fx <- case lookups x fixDecls of
                        [] -> return Nothing
                        (fx:fxs) | null fxs -> return (Just fx)
                                 | otherwise -> fail $ "too many fixity declarations for " ++ x ++ " in " ++ moduleName
             case (lookups x termDefs, lookups x typeSigs, lookups x typeDefs, lookups x kindSigs, fx) of
                  (tm : tms, [], [], [], fx)
                    | null tms -> return (TmDecl (x : moduleNames) Nothing tm fx)
                    | otherwise -> fail $ "too many definitions for " ++ x
                  (tm : tms, ty : tys, [], [], fx)
                    | null tms, null tys -> return (TmDecl (x : moduleNames) (Just ty) tm fx)
                    | not (null tms) -> fail $ "too many definitions for " ++ x
                    | otherwise -> fail $ "too many type signatures for " ++ x
                  ([], [], ty : tys, k : ks, _)
                    | null tys, null ks -> return (TyDecl (x : moduleNames) k ty)
                    | not (null tys) -> fail $ "too many definitions for " ++ x
                    | otherwise -> fail $ "too many kind signatures for " ++ x
                  ([], [], [], [], _) -> fail $ "no definition for " ++ x
                  r -> fail $ "too much definition of " ++ x

        moduleName = intercalate "." (reverse moduleNames)




parse :: String -> [String] -> String -> IO (Program Parsed)
parse fileName moduleNames s =
  do let tls = evalState (runParserT (prog moduleNames <* eof) fileName s) []
     case tls of
       Left err -> do hPutStrLn stderr (errorBundlePretty err)
                      exitFailure
       Right tls -> return tls
