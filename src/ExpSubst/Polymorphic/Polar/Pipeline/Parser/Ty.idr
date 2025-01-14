module ExpSubst.Polymorphic.Polar.Pipeline.Parser.Ty

import ExpSubst.Polymorphic.Polar.Raw
import ExpSubst.Polymorphic.Polar.Ty

import Frontend.Tokenizer
import Text.Parse.Core
import Text.Parse
import Text.Bounds
import Data.List1
--import Text.Parser.Expression
--import ExpSubst.Polymorphic.CBV.Pipeline.Parser.Common

%default total

public export
0 Rule : Bool -> Type -> Type
Rule b t = Grammar b () Token String t

public export
variable : Rule True String
variable = terminal (\case (TStr p) => Just p ; _ => Nothing)

setOrOp : Token -> Token -> Rule True Kind  
setOrOp set op = 
    (is set >> pure Set) <|>
    (is op >> pure Op) 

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
  trueTy : Rule True Ty
  trueTy = do
    is (TStr "T")
    pure True

  public export
  -- 0 : Ty
  zeroTy : Rule True Ty
  zeroTy = do
    is (TInt 0)
    pure Zero

  public export
  falseTy : Rule True Ty
  falseTy = do
    is (TStr "F")
    pure False

  public export
  -- Mu : Name -> Ty -> Ty
  -- Mu a . 1 + a * x
  parseMu : (Bool, Kind) -> Rule True Ty
  parseMu vc = do
    is TMu
    v <- variable
    is TDot
    ty <- assert_total (term vc)
    pure (Mu v ty)

  public export
  --  Exists : Name -> Ty -> Ty
  -- exists a . a ~> Bool
  parseExists : (Bool, Kind) -> Rule True Ty
  parseExists vc = do
    is TExists
    v <- variable
    is TDot
    ty <- assert_total (term vc)
    pure (Exists v ty)

  varOrCoVar : (Bool, Kind) -> Rule True Ty
  varOrCoVar (b, k) = do
    v <- variable
--    k <- setOrOp TPlus TMinus
    pure (if b then TVar (v, k) else TCoVar (v, k))

  tens : (Bool, Kind) -> Rule True Ty 
  tens v = do 
    ts <- parensExpr $ sepBy1 (is TTen) (assert_total $ term v)
    pure (NTen (forget ts))

  pars : (Bool, Kind) -> Rule True Ty 
  pars v = do 
    ts <- parensExpr $ sepBy1 (is TPipe) (assert_total $ term v)
    pure (NPar (forget ts))

  sums : (Bool, Kind) -> Rule True Ty 
  sums v = do 
    ts <- parensExpr $ sepBy1 (is TPlus) (assert_total $ term v)
    pure (Variant (map (\a => ("t", a)) (forget ts)))

  public export
  term : (Bool, Kind) -> Rule True Ty
  term vs =
    oneTy
    <|> zeroTy
    <|> oneTy
    <|> falseTy 
    <|> trueTy
    <|> tens vs
    <|> sums vs
    <|> varOrCoVar vs

  public export
  topExpr : (Bool, Kind) -> Rule True Ty
  topExpr vs = assert_total $ term vs
    <|> assert_total (parseMu vs)
    <|> assert_total (parseExists vs)

public export
namedTy : (Bool, Kind) -> Rule True (String, Ty)
namedTy vs = do
  name <- variable
  is TColon
  ty <- topExpr vs
  pure (name, ty)

-- Parsing Signatures
public export
CtxTy : Type
CtxTy = List (Name, Ty)

-- Parsing one side of a context
-- LHS has type variables, so we pass True to namedTy
-- RHS has type covariables, so we pass False to namedTy
public export
ctx : (Bool, Kind) -> Rule False CtxTy
ctx k = sepBy (is TComma) (parensExpr (namedTy k))

public export
signatureSet : Rule True (CtxTy, CtxTy, Kind)
signatureSet = do
  lhs <- ctx (True, Set)
  is TTurnstile
  rhs <- ctx (False, Set)
  pure (lhs, rhs, Set)

public export
signatureOp : Rule True (CtxTy, CtxTy, Kind)
signatureOp = do
  lhs <- ctx (True, Op)
  is TTurnstileOp
  rhs <- ctx (False, Op)
  pure (lhs, rhs, Op)

public export
signature : Rule True (CtxTy, CtxTy, Kind)
signature = signatureOp <|> signatureSet
