module ExpSubst.Polymorphic.Polar.TypeChecker

import ExpSubst.Polymorphic.Polar.Derivation

import ExpSubst.Polymorphic.Polar.Scoped
import ExpSubst.Polymorphic.Polar.Kind
import Data.List.Elem
import Ctxs.Foc
import Ctxs.FocQuant

data CheckV : (ctx : Ctx ls rs) -> (ty : AllFoc (Ty' ls rs) ctx.foc) -> (dtys : AllCtx1 Scope ctx.ctxd) -> Value ctx -> Type where
  YesV : (gtys : AllCtx1 Scope gn) -> (v : Value (C gn (Yes k) dn) (gtys, Yes tya, dtys) val)
    -> CheckV (C gn (Yes k) dn) (Yes tya) dtys val

data CheckT : (ctx : Ctx ls rs) -> (ty : AllFoc (Ty' ls rs) ctx.foc) -> (dtys : AllCtx1 Scope ctx.ctxd) -> Term ctx -> Type where
  YesT : (gtys : AllCtx1 Scope gn) -> (v : Term (C gn (Yes k) dn) (gtys, Yes tya, dtys) val)
    -> CheckT (C gn (Yes k) dn) (Yes tya) dtys val

data SynthM : (ctx : Ctx ls rs) -> (dtys : AllCtx1 Scope ctx.ctxd) -> Match ctx -> Type where
  YesM : (gtys : AllCtx1 Scope gn) -> (ty : Ty ls k rs) -> (v : Match (C gn (Yes k) dn) (gtys, Yes ty, dtys) match) -> SynthM (C gn (Yes k) dn) dtys match

data CheckC : (ctx : Ctx ls rs) -> (dtys : AllCtx1 Scope ctx.ctxd) -> Cmd ctx -> Type where
  YesC : (gtys : AllCtx1 Scope gn) -> (v : Cmd (C gn No dn) (gtys, No, dtys) cmd) -> CheckC (C gn No dn) dtys cmd

mutual
  checkValue : (ctx : Ctx ls rs) -> (ty : AllFoc (Ty' ls rs) ctx.foc) -> (dtys : AllCtx1 Scope ctx.ctxd) -> (val : Value ctx)
    -> Either String (CheckV ctx ty dtys val)
  checkValue (C [(s, k)] (Yes k) []) (Yes x) [] Var = ?x0_2
  checkValue (C g (Yes k) d) ty dtys (Pair x y z w) = ?checkValue_rhs_0
  checkValue (C g (Yes k) d) ty dtys (Inl x) = ?checkValue_rhs_1
  checkValue (C g (Yes k) d) ty dtys (Inr x) = ?checkValue_rhs_2
  checkValue (C [] (Yes k) []) ty dtys Triv = ?checkValue_rhs_3
  checkValue (C g (Yes k) d) ty dtys (Neg x y) = ?checkValue_rhs_4
  checkValue (C g (Yes k) d) ty dtys (Down x y) = ?checkValue_rhs_5

  checkValue (C g (Yes Set) d) (Yes (Exists s y)) dtys (Pack a x) = ?checkValue_rhs_17
  checkValue (C g (Yes k) d) _ dtys (Pack a x) = ?chseckValue_rhs_8

  checkValue (C g (Yes k) d) ty dtys (In x) = ?checkValue_rhs_7

  synthMatch : (ctx : Ctx ls rs) -> (dtys : AllCtx1 Scope ctx.ctxd) -> (match : Match ctx)
    -> Either String (SynthM ctx dtys match)
  synthMatch ctx dtys match = ?synthMatch_rhs


{-
  checkValue ks gs d k' (Exists s f) (Pack {k} ty v) with (decEq s k)
    checkValue ks gs d k' (Exists s f) (Pack {k=s} ty v) | (Yes Refl) with (checkValue ks gs d k' (subst1t f ty) v)
      checkValue ks gs d k' (Exists s f) (Pack {k=s} ty v) | (Yes Refl) | OkV gm dm v dv
        =  OkV gm dm (Pack ty v) (Pack dv)
      checkValue ks gs d k' (Exists s f) (Pack {k=s} ty v) | (Yes Refl) | BadV = BadV
    checkValue ks gs d k' (Exists s f) (Pack {k} ty v) | (No contra) = BadV
  checkValue ks gs d k ty (Pack ty' x)          = BadV
