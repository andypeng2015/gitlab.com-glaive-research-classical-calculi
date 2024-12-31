module ExpSubst.Polymorphic.CBV.Pipeline.Parser.Ty

import ExpSubst.Polymorphic.CBV.Raw

import Frontend.Tokenizer
import Text.Parser
import Text.Bounds
import Text.Parser.Expression

%default total

public export
0 Rule : Bool -> Type -> Type
Rule b t = Grammar () Token b t

variable : Rule True String
variable = terminal "expected variable" (\case (TStr p) => Just p ; _ => Nothing)

is : Eq tkn => tkn ->
        Grammar () tkn True ()
is k = terminal "Unrecognised input" $
    \t => if t == k
             then Just ()
             else Nothing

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

