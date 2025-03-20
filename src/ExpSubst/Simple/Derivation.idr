module ExpSubst.Simple.Derivation

import ExpSubst.Simple.Scoped as Scoped
import Data.List.Quantifiers
import Data.SnocList.Quantifiers
import Ctxs.Cover as C
import Ctxs.SnocCover as S
import Ctxs.IxCover as C
import Ctxs.IxSnocCover as S

import Ctxs.Foc
import Ctxs.FocQuant
import Decidable.Equality

public export
DecEq (Ty k) where
  decEq x x' = ?xl

public export
Scope : (String, Kind) -> Type
Scope rec = Ty (snd rec)

public export
CtxTy : Ctx -> Type
CtxTy ctx = (All Scope ctx.ctxg, AllFoc Ty ctx.foc, All Scope ctx.ctxd)

mutual
  public export
  data Cmd : (ctx : Ctx) -> CtxTy ctx -> Scoped.Cmd ctx -> Type where
    C : Term (C g1 (Yes k) d1) (gtys1, tya, dtys1) trm
      -> Match (C g2 (Yes k) d2) (gtys2, tya, dtys2) match
      -> (covg : Cover g1 g2 g) -> (covd : Cover d1 d2 d)
      -> (covtyg : IxCover covg gtys1 gtys2 gtys)
      -> (covtyd : C.IxCover covd dtys1 dtys2 dtys)
      -> Cmd (C g No d) (gtys, No, dtys) (Cut covg covd trm match)

  public export
  data Term : (ctx : Ctx) -> CtxTy ctx -> Scoped.Term ctx -> Type where
    Val : Value (C gns (Yes k) dns) (gtys, Yes tya, dtys) val
       -> Term (C gns (Yes k) dns) (gtys, Yes tya, dtys) (Val trm)

    Mu  : (s : String) -> {0 cmd : Cmd (C gns No ((s, k) :: dns))}
       -> Cmd (C gns No ((s, k) :: dns)) (gtys, No, ((tya) :: dtys)) cmd
       -> Term (C gns (Yes k) dns) (gtys, Yes tya, dtys) (Mu s cmd)

  public export
  data Value : (ctx : Ctx) -> CtxTy ctx -> Scoped.Value ctx -> Type where
    Var : {s : String} -> (ty : Ty k) -> Value (C [< (s, k)] (Yes k) []) ([< ty], Yes ty, []) Var
    Pair  : Value (C gns (Yes k) dns) (gtys, Yes tya, dtys) val1
         -> Value (C gns (Yes k) dns) (gtys, Yes tyb, dtys) val2
         -> Value (C gns (Yes k) dns) (gtys, (Yes $ Mult tya tyb), dtys) (Pair covl covr val1 val2)
    Inl   : Value (C gns (Yes k) dns) (gtys, Yes tya, dtys) val1 -> Value (C gns (Yes k) dns) (gtys, Yes (Add tya tyb), dtys) (Inl val1)
    Inr   : Value (C gns (Yes k) dns) (gtys, Yes tyb, dtys) val2 -> Value (C gns (Yes k) dns) (gtys, Yes (Add tya tyb), dtys) (Inr val2)
    Triv  : Value (C [<] (Yes k) []) ([<], Yes tya, []) Triv

    Neg  : {op : Kind} -> {0 val : Value (C gns (Yes op) dns)} -> {0 ty : Ty op}
      -> (prf : Dual op k) -> Value (C gns (Yes op) dns) (gtys, Yes ty, dtys) val
      -> Value (C gns (Yes k) dns) (gtys, Yes (Not prf ty), dtys) (Neg prf val)

    Down  : {op : Kind} -> {0 match : Match (C gns (Yes op) dns)} -> {0 ty : Ty op}
      -> (prf : Dual op k) -> Match (C gns (Yes op) dns) (gtys, Yes ty, dtys) match
      -> Value (C gns (Yes k) dns) (gtys, Yes (Shift prf ty), dtys) (Down prf match)

--    Lam  : (l, r : String) -> Cmd (g:< (l, Set), Set, (r, Set)::d) -> Value (g, Set, d)
-- TODO: Compare with Lam that has proper kinds

  public export
  data Match : (ctx : Ctx) -> CtxTy ctx -> Scoped.Match ctx -> Type where
    CoVar : {s : String} -> (ty : Ty k) -> Match (C [<] (Yes k) [(s, k)]) ([<], Yes ty, [ty]) CoVar
    Mut     : (s : String) -> {0 cmd : Cmd (C (gns :< (s, k)) No dns)}
            -> Cmd (C (gns :< (s, k)) No dns) (gtys :< tya, No, dtys) cmd
            ->  Match (C gns (Yes k) dns) (gtys, Yes tya, dtys) (Mut s cmd)
    MatP     : (sa, sb : String) -> {0 cmd : Cmd (C (gns :< (sa, k) :< (sb, k)) No dns)}
            -> Cmd (C (gns :< (sa, k) :< (sb, k)) No dns) (gtys :< tya :< tyb, No, dtys) cmd
            ->  Match (C gns (Yes k) dns) (gtys, Yes (Mult tya tyb), dtys) (MatP sa sb cmd)
    MatS     : (sa, sb : String) -> {0 cmd1 : Cmd (C (gns1 :< (sa, k)) No dns)}
            -> {0 cmd2 : Cmd (C (gns2 :< (sb, k)) No dns)}
            -> Cmd (C (gns1 :< (sa, k)) No dns) (gtys1 :< tya, No, dtys) cmd1
            -> Cmd (C (gns2 :< (sb, k)) No dns) (gtys2 :< tyb, No, dtys) cmd2
            -> Match (C gns (Yes k) dns) (gtys, Yes (Add tya tyb), dtys) (MatS covl covr sa sb cmd1 cmd2)
    MatNeg  : (prf : Dual op k) -> (s : String) -> {0 cmd : Cmd (C (gns :< (s, op)) No dns)}
            -> Cmd (C (gns :< (s, op)) No dns) (gtys :< ty, No, dtys) cmd
            -> Match (C gns (Yes k) dns) (gtys, Yes (Not prf ty), dtys) (MatNeg prf s cmd)

    MatDown  : (prf : Dual op k) -> (s : String) -> {0 cmd : Cmd (C gns No ((s, op) :: dns))}
            -> (ann : Ty op) -> Cmd (C gns No ((s, op) :: dns)) (gtys, No, ty :: dtys) cmd
            -> Match (C gns (Yes k) dns) (gtys, Yes (Shift prf ty), dtys) (MatDown prf s ann cmd)

--    AppC    : Value (g, Set, d) -> Match (g, Set, d) -> Match (g, Set, d)
