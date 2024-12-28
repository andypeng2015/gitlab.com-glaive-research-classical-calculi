module ExpSubst.Polymorphic.CBV.Pipeline.Parser.Ty

import ExpSubst.Polymorphic.CBV.Raw
import ExpSubst.Polymorphic.CBV.Pipeline.Parser.Common

import Frontend.Tokenizer
import Text.Parse.Core

%default total

public export
parensExpr : Rule True a -> Rule True a
parensExpr expr = do
  token LParen
  e <- expr
  token RParen
  pure e

-- Parsing Types

public export
parseTy : Bool -> Rule True Ty
parseExpr : Bool -> Rule True Ty

public export
-- variables are on LHS, covariables are on the RHS
varOrCoVar : Bool -> Rule True Ty
varOrCoVar True  = do
  v <- variable
  pure (TVar v)
varOrCoVar False = do
  v <- variable
  pure (TCoVar v)

public export
-- 0 : Ty
zeroTy : Rule True Ty
zeroTy = do
  token TZero
  pure Zero

public export
-- 1 : Ty
oneTy : Rule True Ty
oneTy = do
  token TOne
  pure One

public export
--  (+) : Ty -> Ty -> Ty
parsePlus : Bool -> Rule True Ty
parsePlus vc = do
  t1 <- parseExpr vc
  token TPlus
  t2 <- parseTy vc
  pure (t1 + t2)

public export
--  (*)  : Ty -> Ty -> Ty
parseTen : Bool -> Rule True Ty
parseTen vc = do
  t1 <- parseExpr vc
  token TTen
  t2 <- parseTy vc
  pure (t1 `Ten` t2)

public export
--  (~>) : Ty -> Ty -> Ty
parseFun : Bool -> Rule True Ty
parseFun vc = do
  t1 <- parseExpr vc
  token TSwirl -- TODO: replace by TFun
  token TGreaterThan -- TODO: replace by TFun
  t2 <- parseTy vc
  pure (t1 ~> t2)

public export
-- Mu : Name -> Ty -> Ty
-- Mu a . 1 + a * x
parseMu : Bool -> Rule True Ty
parseMu vc = do
  token TMu
  v <- variable
  token TDot
  ty <- parseTy vc
  pure (Fix v ty)

public export
--  Exists : Name -> Ty -> Ty
-- exists a . a ~> Bool
parseExists : Bool -> Rule True Ty
parseExists vc = do
  token TExists
  v <- variable
  token TPipe
  ty <- parseTy vc
  pure (Exists v ty)

parseExpr vs =
      varOrCoVar vs
  <|> zeroTy
  <|> oneTy
  <|> parseMu vs
  <|> parseExists vs
  <|> parensExpr (parseTy vs)

parseTy vs =
      varOrCoVar vs
  <|> zeroTy
  <|> oneTy
  <|> assert_total (parsePlus vs)
  <|> assert_total (parseTen vs)
  <|> assert_total (parseFun vs)
  <|> assert_total (parseMu vs)
  <|> assert_total (parseExists vs)

public export
namedTy : Bool -> Rule True (String, Ty)
namedTy vs = do
  name <- variable
  token TColon
  ty <- parseTy vs
  pure (name, ty)

-- Parsing Signatures
public export
Sig : Type
Sig = (List (Name, Ty), List (Name, Ty))

-- Parsing one side of a context
-- LHS has type variables, so we pass True to namedTy
public export
lhs : Rule False (List (String, Ty))
lhs = do
  typs <- sepBy (token TComma) (parensExpr (namedTy True))
  pure typs

-- RHS has type covariables, so we pass False to namedTy
public export
rhs : Rule False (List (String, Ty))
rhs = do
  typs <- sepBy (token TComma) (parensExpr (namedTy False))
  pure typs

public export
signature : Rule True Sig
signature = do
  lhs <- lhs
  token TColon
  token TDash -- TODO: replace by TTurnstile
  rhs <- rhs
  pure (lhs, rhs)

