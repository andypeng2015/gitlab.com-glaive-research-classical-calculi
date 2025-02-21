module ExpSubst.Simple.Scoped

import Data.List.Elem
import Ctxs.SubList
import Ctxs.Run
import ExpSubst.Simple.SnocVect
import Data.Vect

public export
data Kind : Type where
  Set : Kind
  Op : Kind

public export
data Dual : Kind -> Kind -> Type where
  L : Dual Set Op
  R : Dual Op Set

public export
Ctx : Nat -> Nat -> Type
Ctx n m = (SnocVect n (String, Kind), Kind, Vect m (String, Kind))

public export
getKind : Ctx n m -> Kind
getKind (l, k, r) = k

--public export
--data Elem : (k : Kind) -> Ty k -> Ctx -> Type where
--  Here  : Elem k x (x :: xs)
--  There : Elem k x ys -> Elem k x (y::ys)

mutual
  public export
  data Cmd : Ctx n m -> Type where
    C : Term (g1, k, d) -> Match (g2, k, d) -> g = g1 ++ g2 ->Cmd (g, k, d)

  public export
  data Term : Ctx n m -> Type where
    Val : Value (g, k, d) -> Term (g, k, d)
    Mu  : (s : String) -> Cmd (g, k, ((s, k) :: d)) -> Term (g, k, d)

  public export
  data Value : Ctx n m -> Type where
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
  data Match : Ctx n m -> Type where
--    CoVar  : {s : String} -> Map1 {ks} s k d -> Match {ls, rs=ks} (g, k, d)
    Mut     : (s : String) -> Cmd (g :< (s, k), k, d) -> Match (g, k, d)
    MatP    : (sa, sb : String) -> Cmd (g :< (sa, k) :< (sb, k), k, d)  -> Match (g, k, d)
    MatS    : (sa, sb : String) -> Cmd (g :< (sa, k), k, d) -> Cmd (g :< (sb, k), k, d) -> Match (g, k, d)
    MatNeg  : {op : Kind} -> Dual op k -> (s : String) -> Cmd (g :< (s, op), op, d) -> Match (g, k, d)
    MatDown : {op : Kind} -> Dual op k -> (s : String) -> Cmd (g, op, ((s, op)::d)) -> Match (g, k, d)
    AppC    : Value (g, Set, d) -> Match (g, Set, d) -> Match (g, Set, d)
