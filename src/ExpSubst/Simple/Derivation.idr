module ExpSubst.Simple.Derivation

import ExpSubst.Simple.Scoped as Scoped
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
data Foc : Type -> Type where
  No : Foc a
  Yes : a -> Foc a

public export
CtxTy : Nat -> Kind -> Nat -> Type
CtxTy n k m = (SnocVect n (Ty k), Foc (Ty k), Vect m (Ty k))

--public export
--data Elem : (k : Kind) -> Ty k -> Ctx -> Type where
--  Here  : Elem k x (x :: xs)
--  There : Elem k x ys -> Elem k x (y::ys)

mutual
  public export
  data Cmd : (ctx : Ctx n m) -> CtxTy n k m -> Scoped.Cmd ctx -> Type where
    C : Term (gns1, k, dns) (gtys1, tya, dtys) trm -> Match (gns2, k, dns) (gtys2, tya, dtys) match
      -> (covn : gns = gns1++gns2) -> (covty : gtys = gtys1++gtys2)
      -> Cmd (gns, k, dns) (gtys, No, dtys1) (C {g=gns, g1=gns1, g2=gns2} trm match covn)

  public export
  data Term : (ctx : Ctx n m) -> CtxTy n k m -> Scoped.Term ctx -> Type where
    Val : Value (gns, k, dns) (gtys, Yes tya, dtys) val -> Term (gns, k, dns) (gtys, Yes tya, dtys) (Val trm)

    Mu  : (s : String) -> {0 cmd : Cmd (gns, (k, (s, k) :: dns))}
        -> Cmd (gns, k, ((s, k) :: dns)) (gtys, No, ((tya) :: dtys)) cmd
        -> Term (gns, k, dns) (gtys, Yes tya, dtys) (Mu s cmd)

  public export
  data Value : (ctx : Ctx n m) -> CtxTy n k m -> Scoped.Value ctx -> Type where
--    Var : {s : String} -> Map1 {ks} s k g -> Value {ls=ks, rs} (g, k, d)
    Pair  : Value (gns, k, dns) (gtys, Yes tya, dtys) val1 -> Value (gns, k, dns) (gtys, Yes tyb, dtys) val2
        -> Value (gns, k, dns) (gtys, (Yes $ Mult tya tyb), dtys) (Pair val1 val2)
    Inl   : Value (gns, k, dns) (gtys, Yes tya, dtys) val1 -> Value (gns, k, dns) (gtys, Yes tya, dtys) (Inl val1)
    Inr   : Value (gns, k, dns) (gtys, Yes tya, dtys) val1 -> Value (gns, k, dns) (gtys, Yes tya, dtys) (Inr val1)
--    Triv  : Value (g, k, d)
--    Neg  : {op : Kind} -> Dual op k -> Value (g, op, d) -> Value (g, k, d)
--    Down : {op : Kind} -> Dual op k -> Match (g, op, d) -> Value (g, k, d)
--    Lam  : (l, r : String) -> Cmd (g:< (l, Set), Set, (r, Set)::d) -> Value (g, Set, d)
    -- TODO: Compare with Lam that has proper kinds

  public export
  data Match : (ctx : Ctx n m) -> CtxTy n k m -> Scoped.Match ctx -> Type where
--    CoVar  : {s : String} -> Map1 {ks} s k d -> Match {ls, rs=ks} (g, k, d)
    Mut     : (s : String) -> {cmd : Cmd (gns :< (s, k), k, dns)}
            -> Cmd (gns :< (s, k), k, dns) (gtys :< tya, No, dtys) cmd
            ->  Match (gns, k, dns) (gtys, Yes tya, dtys) (Mut s cmd)

--    MatP    : (sa, sb : String) -> Cmd (g :< (sa, k) :< (sb, k), k, d)  -> Match (g, k, d)
--    MatS    : (sa, sb : String) -> Cmd (g :< (sa, k), k, d) -> Cmd (g :< (sb, k), k, d) -> Match (g, k, d)
--    MatNeg  : {op : Kind} -> Dual op k -> (s : String) -> Cmd (g :< (s, op), op, d) -> Match (g, k, d)
--    MatDown : {op : Kind} -> Dual op k -> (s : String) -> Cmd (g, op, ((s, op)::d)) -> Match (g, k, d)
--    AppC    : Value (g, Set, d) -> Match (g, Set, d) -> Match (g, Set, d)
