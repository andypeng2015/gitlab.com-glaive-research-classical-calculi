module ExpSubst.Polymorphic.CBV.Pipeline.Parser.Ty

import ExpSubst.Polymorphic.CBV.Raw

import Frontend.Tokenizer
import Text.Parser
import Text.Bounds
import Text.Parser.Expression
import ExpSubst.Polymorphic.CBV.Pipeline.Parser.Common
import Ctxs.Ctx1 

%default total

public export
parensExpr : Rule True a -> Rule True a
parensExpr expr = do
  is LParen
  e <- expr
  is RParen
  pure e

mutual
  public export
  -- Mu : Name -> Ty -> Ty
  -- Mu a . 1 + a * x
  parseMu : Bool -> Rule True Ty
  parseMu vc = do
    is TMu
    v <- variable
    is TDot
    ty <- assert_total (expr vc)
    pure (Fix v ty)

  public export
  --  Exists : Name -> Ty -> Ty
  -- exists a . a ~> Bool
  parseExists : Bool -> Rule True Ty
  parseExists vc = do
    is TExists
    v <- variable
    is TDot
    ty <- assert_total (expr vc)
    pure (Exists v ty)

  varOrCoVar : Bool -> Rule True Ty
  varOrCoVar True  = do
    v <- variable
    pure (TVar v)
  varOrCoVar False = do
    v <- variable
    pure (TCoVar v)

  term : Bool -> Rule True Ty
  term vs =
        varOrCoVar vs
    <|> parensExpr (expr vs)

  expr : Bool -> Rule True Ty
  expr vs = buildExpressionParser [
    [ Infix (Ten <$ is TTen) AssocLeft
    ],
    [ Infix ((+) <$ is TPlus) AssocLeft
    ],
    [ Infix ((~>) <$ is TFun) AssocLeft
    ]
  ] (assert_total $ term vs)

  topExpr : Bool -> Rule True Ty
  topExpr vs = assert_total $ expr vs
    <|> assert_total (parseMu vs)
    <|> assert_total (parseExists vs)

public export
namedTy : Bool -> Rule True (String, Ty)
namedTy vs = do
  name <- variable
  is TColon
  ty <- topExpr vs
  pure (name, ty)

-- Parsing Signatures
public export
Sig : Type
Sig = (List (Name, Ty), List (Name, Ty))

-- Parsing one side of a context
-- LHS has type variables, so we pass True to namedTy
public export
lhs : Rule False (List (String, Ty))
lhs = sepBy (is TComma) (parensExpr (namedTy True))

-- RHS has type covariables, so we pass False to namedTy
public export
rhs : Rule False (List (String, Ty))
rhs = sepBy (is TComma) (parensExpr (namedTy False))

public export
signature : Rule True Sig
signature = do
  lhs <- lhs
  is TTurnstile
  rhs <- rhs
  pure (lhs, rhs)

record Sig1 where 
  constructor S
  ctxa : List Name 
  ctxb : List Name
  ctxg : Ctx1 {b=Name} (Name, Ty) ctxa  
  ctxd : Ctx1 {b=Name} (Name, Ty) ctxb  

sepByCtx : {c : Bool} ->
        (sep : Grammar state tok True s) ->
        (p : Grammar state tok c a) ->
        Grammar state tok False (List a)
sepByCtx sep p = option [] $ forget <$> sepBy1 sep p

public export
lhs1 : Rule False (List (String, Ty))
lhs1 = sepBy (is TComma) (parensExpr (namedTy True))

-- RHS has type covariables, so we pass False to namedTy
public export
rhs1 : Rule False (List (String, Ty))
rhs1 = sepBy (is TComma) (parensExpr (namedTy False))


public export
signature1 : Rule True Sig
signature1 = do
  lhs <- lhs
  is TTurnstile
  rhs <- rhs
  pure (lhs, rhs)

{-

-- Parsing Types

-- <number> ::= <digit>+
-- <arr> ::= <arr> '~>' <expr> | <expr>
-- <expr> ::= <expr> '+' <term> | <term>
-- <term> ::= <term> '*' <atom> | <atom>
-- <atom> ::= '(' <arr> ')' | <number>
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


parseTerm vs = Ten <$> assert_total (parseTerm vs) <* token TTen *> parseTerminal vs  <|> parseTerminal vs
parseExpr vs = (+) <$> assert_total (parseExpr vs) <* token TPlus *> parseTerm vs  <|> parseTerm vs
parseArrow vs = (~>) <$> assert_total (parseArrow vs) <* token TFun *> parseExpr vs  <|> parseExpr vs

parseTerminal vs =
      varOrCoVar vs
  <|> zeroTy
  <|> oneTy
  <|> assert_total (parseMu vs)
  <|> assert_total (parseExists vs)
  <|> parensExpr (parseTy vs)

parseTy vs =
      (assert_total $ parseArrow vs)


