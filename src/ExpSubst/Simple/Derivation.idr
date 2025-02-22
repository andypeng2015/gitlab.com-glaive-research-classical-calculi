module ExpSubst.Simple.Derivation

import ExpSubst.Simple.Scoped as Scoped
import ExpSubst.Simple.SnocVect
import Data.Vect
import Data.List.Quantifiers
import Data.SnocList.Quantifiers
import Ctxs.Cover
import Ctxs.SnocCover
import Ctxs.IxCover
import Ctxs.IxSnocCover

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
Scope : (String, Kind) -> Type
Scope rec = Ty (snd rec)

public export
CtxTy : {k : Kind} -> Ctx k -> Type
CtxTy ctx = (All Scope ctx.ctxg, Foc (Ty k), All Scope ctx.ctxd)


--CtxTy' : {k : Kind} -> Ctx k -> Type
--CtxTy' ctx = All Scope ctx.ctxg

--exCtx : CtxTy' (Con [< ("s", Set)] [])
--exCtx = [< Zero]

--public export
--data Elem : (k : Kind) -> Ty k -> Ctx -> Type where
--  Here  : Elem k x (x :: xs)
--  There : Elem k x ys -> Elem k x (y::ys)

mutual
  public export
  data Cmd : (ctx : Ctx k) -> CtxTy ctx -> Scoped.Cmd ctx -> Type where
    C : Term (Con g1 d1) (gtys1, tya, dtys1) trm
      -> Match (Con g2 d2) (gtys2, tya, dtys2) match
      -> (covg : Cover g1 g2 g) -> (covd : Cover d1 d2 d)
      -> (covtyg : IxCover gtys1 gtys2 gtys)
      -> (covtyd : IxCover dtys1 dtys2 dtys)
      -> Cmd (Con g d) (gtys, No, dtys) (C (ProConv (covg, covd) trm match))

  public export
  data Term : (ctx : Ctx k) -> CtxTy ctx -> Scoped.Term ctx -> Type where
    Val : Value (Con gns dns) (gtys, Yes tya, dtys) val
       -> Term (Con gns dns) (gtys, Yes tya, dtys) (Val trm)

    Mu  : (s : String) -> {0 cmd : Cmd (Con gns ((s, k) :: dns))}
       -> Cmd (Con gns ((s, k) :: dns)) (gtys, No, ((tya) :: dtys)) cmd
       -> Term (Con gns dns) (gtys, Yes tya, dtys) (Mu s cmd)

  public export
  data Value : (ctx : Ctx k) -> CtxTy ctx -> Scoped.Value ctx -> Type where
    Var : {s : String} -> (ty : Ty k) -> Value (exl s k Empty) ([< ty], Yes ty, []) Var
    Pair  : Value (Con gns dns) (gtys, Yes tya, dtys) val1
         -> Value (Con gns dns) (gtys, Yes tyb, dtys) val2
         -> Value (Con gns dns) (gtys, (Yes $ Mult tya tyb), dtys) (Pair $ ProConv ?dblcov val1 val2)
    Inl   : Value (Con gns dns) (gtys, Yes tya, dtys) val1 -> Value (Con gns dns) (gtys, Yes tya, dtys) (Inl val1)
    Inr   : Value (Con gns dns) (gtys, Yes tya, dtys) val1 -> Value (Con gns dns) (gtys, Yes tya, dtys) (Inr val1)
    Triv  : Value Empty ([<], Yes tya, []) Triv

--    Neg  : {op : Kind} -> Dual op k -> Value (g, op, d) -> Value (g, k, d)
--    Down : {op : Kind} -> Dual op k -> Match (g, op, d) -> Value (g, k, d)
--    Lam  : (l, r : String) -> Cmd (g:< (l, Set), Set, (r, Set)::d) -> Value (g, Set, d)
    -- TODO: Compare with Lam that has proper kinds

  public export
  data Match : (ctx : Ctx k) -> CtxTy ctx -> Scoped.Match ctx -> Type where
    CoVar : {s : String} -> (ty : Ty k) -> Match (exr s k Empty) ([<], Yes ty, [ty]) CoVar
    Mut     : (s : String) -> {0 cmd : Cmd (Con (gns :< (s, k)) dns)}
            -> Cmd (Con (gns :< (s, k)) dns) (gtys :< tya, No, dtys) cmd
            ->  Match (Con gns dns) (gtys, Yes tya, dtys) (Mut s cmd)

--    MatP    : (sa, sb : String) -> Cmd (g :< (sa, k) :< (sb, k), k, d)  -> Match (g, k, d)
--    MatS    : (sa, sb : String) -> Cmd (g :< (sa, k), k, d) -> Cmd (g :< (sb, k), k, d) -> Match (g, k, d)
--    MatNeg  : {op : Kind} -> Dual op k -> (s : String) -> Cmd (g :< (s, op), op, d) -> Match (g, k, d)
--    MatDown : {op : Kind} -> Dual op k -> (s : String) -> Cmd (g, op, ((s, op)::d)) -> Match (g, k, d)
--    AppC    : Value (g, Set, d) -> Match (g, Set, d) -> Match (g, Set, d)
