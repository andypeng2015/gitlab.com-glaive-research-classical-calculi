module ExpSubst.Polymorphic.Polar.Pipeline.Parser.Ty

import ExpSubst.Polymorphic.Polar.Raw

import Frontend.Tokenizer
import Text.Parse.Core
import Text.Parse
import Text.Bounds
import Data.List1
--import Text.Parser.Expression
--import ExpSubst.Polymorphic.CBV.Pipeline.Parser.Common

%default total

--is : Eq a => a -> Grammar True () a e ()
--is x = terminal (\y => if x == y then Just () else Nothing)

public export
0 Rule : Bool -> Type -> Type
Rule b t = Grammar b () Token String t

public export
variable : Rule True String
variable = terminal (\case (TStr p) => Just p ; _ => Nothing)

public export
parensExpr : Rule True a -> Rule True a
parensExpr expr = do
  is LParen
  e <- expr
  is RParen
  pure e

mutual
  public export
  -- 1 : Ty
  oneTy : Rule True Ty
  oneTy = do
    is (TInt 1)
    pure One

  public export
  -- 0 : Ty
  zeroTy : Rule True Ty
  zeroTy = do
    is (TInt 0)
    pure Zero

  public export
  -- Mu : Name -> Ty -> Ty
  -- Mu a . 1 + a * x
  parseMu : Bool -> Rule True Ty
  parseMu vc = do
    is TMu
    v <- variable
    is TDot
    ty <- assert_total (term vc)
    pure (Mu v ty)

  public export
  --  Exists : Name -> Ty -> Ty
  -- exists a . a ~> Bool
  parseExists : Bool -> Rule True Ty
  parseExists vc = do
    is TExists
    v <- variable
    is TDot
    ty <- assert_total (term vc)
    pure (Exists v ty)

  varOrCoVar : Bool -> Rule True Ty
  varOrCoVar True  = do
    v <- variable
    pure (TVar v)
  varOrCoVar False = do
    v <- variable
    pure (TCoVar v)

  tens : Bool -> Rule True Ty 
  tens v = do 
    ts <- parensExpr $ sepBy1 (is TTen) (assert_total $ term v)
    pure (NTen (forget ts))

  sums : Bool -> Rule True Ty 
  sums v = do 
    ts <- parensExpr $ sepBy1 (is TPlus) (assert_total $ term v)
    pure (Variant (map (\a => ("t", a)) (forget ts)))

  term : Bool -> Rule True Ty
  term vs =
        varOrCoVar vs
    <|> oneTy
    <|> zeroTy
    <|> tens vs
    <|> sums vs
--    <|> parensExpr (expr vs)


  public export
  topExpr : Bool -> Rule True Ty
  topExpr vs = assert_total $ term vs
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
  name <- variable 
  is TColon
  lhs <- lhs
  is TTurnstile
  rhs <- rhs
  pure (lhs, rhs)



