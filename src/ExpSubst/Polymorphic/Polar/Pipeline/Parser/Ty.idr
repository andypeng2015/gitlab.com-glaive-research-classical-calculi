module ExpSubst.Polymorphic.Polar.Pipeline.Parser.Ty

import ExpSubst.Polymorphic.Polar.Pipeline.Parser.Common
import ExpSubst.Polymorphic.Polar.Raw
import ExpSubst.Polymorphic.Polar.Ty
import ExpSubst.Polymorphic.Polar.Kind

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
  oneTy : (k : Kind) -> Rule True (Ty k)
  oneTy k = do
    kindTok k (TInt 1) (TStr "T")
    pure One

--  public export
--  trueTy : Rule True Ty
--  trueTy = do
--    is (TStr "T")
--    pure True

  public export
  -- 0 : Ty
  zeroTy : (k : Kind) -> Rule True (Ty k)
  zeroTy k = do
    is (TInt 0)
    --    is (TStr "F")
    pure Zero

  public export
  not : Bool -> (k : Kind) -> Rule True (Ty k)
  not b k = let (op ** prf) = dual k in
    do
      is TNot
      v <- term b op
      pure (Not prf v)

  public export
  -- Mu : Name -> Ty -> Ty
  -- Mu a . 1 + a * x
  parseMu : Bool -> (k : Kind) -> Rule True (Ty k)
  parseMu b k = do
    is TMu
    v <- variable
    is TDot
    ty <- assert_total (term b k)
    pure (Mu v ty)

  public export
  --  Exists : Name -> Ty -> Ty
  -- exists a . a ~> Bool
  parseExists : Bool -> (k : Kind) -> Rule True (Ty k)
  parseExists b k = do
    is TExists
    v <- variable
    is TDot
    ty <- assert_total (term b k)
    pure (Exists v ty)

  varOrCoVar : Bool -> (k : Kind) -> Rule True (Ty k)
  varOrCoVar b k = do
    v <- variable
    pure (if b then TVar v k else TCoVar v k)

  mult : Bool -> (k : Kind) -> Rule True (Ty k)
  mult b Set = do
    ts <- parensExpr $ sepBy1 (is TTen) (assert_total $ term b Set)
    pure (NMult (forget ts))
  mult b Op = do
    ts <- parensExpr $ sepBy1 (is TPipe) (assert_total $ term b Op)
    pure (NMult (forget ts))

--  sums : Bool -> (k : Kind) -> Rule True (Ty k)
--  sums v = do
--    ts <- parensExpr $ sepBy1 (is TPlus) (assert_total $ term v)
--    pure (Variant (map (\a => ("t", a)) (forget ts)))

  public export
  term : Bool -> (k : Kind) -> Rule True (Ty k)
  term b k
      = oneTy k
    <|> zeroTy k
    <|> mult b k
--    <|> sums b k
    <|> varOrCoVar b k

  public export
  topExpr : Bool -> (k : Kind) -> Rule True (Ty k)
  topExpr b k = assert_total $ term b k
    <|> assert_total (parseMu b k)
    <|> assert_total (parseExists b k)

public export
namedTy : Bool -> (k : Kind) -> Rule True (String, (Ty k))
namedTy b k = do
  name <- variable
  is TColon
  ty <- topExpr b k
  pure (name, ty)

-- Parsing Signatures
public export
CtxTy : Kind -> Type
CtxTy k = List (Name, (Ty k))

-- Parsing one side of a context
-- LHS has type variables, so we pass True to namedTy
-- RHS has type covariables, so we pass False to namedTy
public export
ctx : Bool -> (k : Kind) -> Rule False (CtxTy k)
ctx b k = sepBy (is TComma) (parensExpr (namedTy b k))

public export
signatureSet : Rule True (k : Kind ** (CtxTy k, CtxTy k))
signatureSet = do
  lhs <- ctx True Set
  is TTurnstile
  rhs <- ctx False Set
  pure (Set ** (lhs, rhs))

public export
signatureOp : Rule True (k : Kind ** (CtxTy k, CtxTy k))
signatureOp = do
  lhs <- ctx True Op
  is TTurnstileOp
  rhs <- ctx False Op
  pure (Op ** (lhs, rhs))

public export
-- TODO: signatureOp never parses since there is no backtracking
signature : Rule True (k : Kind ** (CtxTy k, CtxTy k))
signature = Try signatureSet <|> signatureOp