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

-- <number> ::= <digit>+
-- <arr> ::= <arr> '~>' <expr> | <expr>
-- <expr> ::= <expr> '+' <term> | <term>
-- <term> ::= <term> '*' <atom> | <atom>
-- <atom> ::= '(' <expr> ')' | <number>
public export
parseTy : Bool -> Rule True Ty
parseTerminal : Bool -> Rule True Ty
parseTerm : Bool -> Rule True Ty
parseExpr : Bool -> Rule True Ty
parseArrow : Bool -> Rule True Ty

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
parsePlus : Bool -> Ty -> Rule True Ty
parsePlus vc t1 = do
  token TPlus
  t2 <- parseTerminal vc
  pure (t1 + t2)

public export
--  (*)  : Ty -> Ty -> Ty
parseTen : Bool -> Ty -> Rule True Ty
parseTen vc t1 = do
  token TTen
  t2 <- parseTerminal vc
  pure (t1 `Ten` t2)

public export
--  (~>) : Ty -> Ty -> Ty
parseFun : Bool -> Ty ->  Rule True Ty
parseFun vc t1 = do
  token TFun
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

parseTerm vs = Ten <$> assert_total (parseTerm vs) <* token TTen *> parseTerminal vs  <|> parseTerminal vs
parseExpr vs = (+) <$> assert_total (parseExpr vs) <* token TPlus *> parseTerm vs  <|> parseTerm vs
parseArrow vs = (~>) <$> assert_total (parseArrow vs) <* token TFun *> parseExpr vs  <|> parseExpr vs

parseTerminal vs =
      varOrCoVar vs
  <|> zeroTy
  <|> oneTy
  <|> parensExpr (parseTy vs)

parseTy vs =
   do exp <- assert_total (parseExpr vs)
      (assert_total (parsePlus vs exp)
        <|> assert_total (parseTen vs exp)
        <|> assert_total (parseFun vs exp))
  <|> varOrCoVar vs
  <|> zeroTy
  <|> oneTy
  <|> assert_total (parseMu vs)
  <|> assert_total (parseExists vs)

public export
namedTy : Bool -> Rule True (String, Ty)
namedTy vs = do
  name <- variable
  token TColon
  ty <- parseArrow vs
  pure (name, ty)

-- Parsing Signatures
public export
Sig : Type
Sig = (List (Name, Ty), List (Name, Ty))

-- Parsing one side of a context
-- LHS has type variables, so we pass True to namedTy
public export
lhs : Rule False (List (String, Ty))
lhs = sepBy (token TComma) (parensExpr (namedTy True))

-- RHS has type covariables, so we pass False to namedTy
public export
rhs : Rule False (List (String, Ty))
rhs = sepBy (token TComma) (parensExpr (namedTy False))

public export
signature : Rule True Sig
signature = do
  lhs <- lhs
  token TTurnstile
  rhs <- rhs
  pure (lhs, rhs)

