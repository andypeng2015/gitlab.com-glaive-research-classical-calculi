module ExpSubst.Simple.Derivation
import ExpSubst.Simple.Scoped
import ExpSubst.Simple.SnocVect
import Data.Vect

public export
data Ty : Kind -> Type where
  Zero : Ty k
  Add : Ty k -> Ty k -> Ty k
  One : Ty k
  Mult : Ty k -> Ty k -> Ty k
  Not : Dual c op -> Ty c -> Ty op
  Shift : Dual c op -> Ty c -> Ty op

--public export
--data Ctx : Type where
--  Nil : Ctx
--  (::) : {k : Kind} -> Ty k -> Ctx -> Ctx

--public export
--(++) : Ctx -> Ctx -> Ctx
--(++) [] as = as
--(++) (x::xs) as = x :: (xs ++ as)

public export
CtxTy : Nat -> Kind -> Nat -> Type
CtxTy n k m = (SnocVect n (String, Ty k), Kind, Vect m (String, Ty k))

--public export
--data Elem : (k : Kind) -> Ty k -> Ctx -> Type where
--  Here  : Elem k x (x :: xs)
--  There : Elem k x ys -> Elem k x (y::ys)

mutual
  public export
  data Cmd : CtxTy n k m -> Type where
    C   : Term (g, k, d) -> Match (g, k, d) -> Cmd (g, k, d)

  public export
  data Term : Ctx -> Type where
    Val : Value (g, k, d) -> Term (g, k, d)
    Mu  : (s : String) -> Cmd (g, k, ((s, k) :: d)) -> Term (g, k, d)

  public export
  data Value : Ctx -> Type where
--    Var : {s : String} -> Map1 {ks} s k g -> Value {ls=ks, rs} (g, k, d)
    Pair  : Value (g, k, d) -> Value (g, k, d) -> Value (g, k, d)
    Inl   : Value (g, k, d) -> Value (g, k, d)
    Inr   : Value (g, k, d) -> Value (g, k, d)
    Triv  : Value (g, k, d)
    Neg  : {op : Kind} -> Dual op k -> Value (g, op, d) -> Value (g, k, d)
    Down : {op : Kind} -> Dual op k -> Match (g, op, d) -> Value (g, k, d)
    Lam  : (l, r : String) -> Cmd (g:< (l, Set), Set, (r, Set)::d) -> Value (g, Set, d)
    -- TODO: Compare with Lam that has proper kinds

  public export
  data Match : Ctx -> Type where
--    CoVar  : {s : String} -> Map1 {ks} s k d -> Match {ls, rs=ks} (g, k, d)
    Mut     : (s : String) -> Cmd (g :< (s, k), k, d) -> Match (g, k, d)
    MatP    : (sa, sb : String) -> Cmd (g :< (sa, k) :< (sb, k), k, d)  -> Match (g, k, d)
    MatS    : (sa, sb : String) -> Cmd (g :< (sa, k), k, d) -> Cmd (g :< (sb, k), k, d) -> Match (g, k, d)
    MatNeg  : {op : Kind} -> Dual op k -> (s : String) -> Cmd (g :< (s, op), op, d) -> Match (g, k, d)
    MatDown : {op : Kind} -> Dual op k -> (s : String) -> Cmd (g, op, ((s, op)::d)) -> Match (g, k, d)
    AppC    : Value (g, Set, d) -> Match (g, Set, d) -> Match (g, Set, d)
