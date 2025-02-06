import ExpSubst.Polymorphic.Polar.TermTyped2

import ExpSubst.Polymorphic.Polar.Kind
import Data.List.Elem
import ExpSubst.Polymorphic.Polar.Ctx
import ExpSubst.Polymorphic.Polar.Scoped2 as Scoped

-- Type-checking DoubleCtx-indexed terms


-- Mostly works? Just need to finish with the weird type errors, maybe by making records
mutual
  forgetCmd : Cmd k ls rs ((gn, dn), tys) -> Scoped.Cmd {ls, rs} k (gn, dn)
--  forgetCmd (C {k} x y) = C (forgetTerm x) (forgetMatch y)
--
--  forgetTerm :  {k : Kind} -> {ty : Ty (ls, k, rs)} -> Term {k, g=gn, d=dn} (gn, gty) ty (dn, dty) -> Term gn k dn

  forgetTerm : Term {k} ls rs ((g, d), tys) ty -> Term {ls, rs} k (g, d)
  forgetTerm (Val x) = Val $ forgetValue x
  forgetTerm (Mu s x) = Mu s $ forgetCmd x

  forgetValue : Value ls rs ((g, d), tys) ty -> Value {ls, rs} k (g, d)

--  forgetValue : Value {g=gn, d=dn} (gn, gty) ty (dn, dty) -> Value gn k dn
--  forgetValue (Pair x y) = Pair (forgetValue x) (forgetValue y)
--  forgetValue (Inl x) = Inl $ forgetValue x
--  forgetValue (Inr x) = Inr $ forgetValue x
--  forgetValue Triv = Triv
----  forgetValue (In x) = ?needSubst --In $ forgetValue x
--  forgetValue (In _ _) = ?forgetValue_missing_case_1
--
--  forgetMatch : CoTerm {k, g=gn, d=dn} (gn, gty) ty (dn, dty) -> Match gn k dn
----  forgetMatch (CoVar {s} x) = CoVar s $ forgetElem x
--  forgetMatch (Mut s x) = Mut s $ forgetCmd x
----  forgetMatch (MatP l r c) = MatP l r (forgetCmd c)
----  forgetMatch (MatS l r c1 c2) = MatS l r (forgetCmd c1) (forgetCmd c2)
--  forgetMatch (Iter _) = ?forgetMatch_missing_case_1
--  forgetMatch (Iter' _) = ?forgetMatch_missing_case_2


data CheckV : (gndn : DoubleCtx (String, Kind) (ls, rs)) -> (dtys : TriangTypes ls rs ctxs) -> (k : Kind) -> Ty (ls, k, rs) -> Value {ls, rs} k gndn -> Type where
  YesV : (gndn : DoubleCtx (String, Kind) (ls, rs))
      -> {gtys : TriangTypes ls rs g}
      -> (t : Value ls rs (gndn, dtys) ty)
      -> CheckV gndn (snds dtys) k ty (forgetValue t)

data CheckT : (gndn : DoubleCtx (String, Kind) (ls, rs)) -> (dtys : TriangTypes ls rs ctxs) -> (k : Kind) -> Ty (ls, k, rs) -> Term {ls, rs} k gndn -> Type where
  YesT : (gndn : DoubleCtx (String, Kind) (ls, rs))
      -> {gtys : TriangTypes ls rs g}
      -> (t : Term ls rs (gndn, dtys) ty)
      -> CheckT gndn (snds dtys) k ty (forgetTerm t)

{-
data CheckV : (gn, dn : Ctx1 (String, Kind) (ls, rs)) -> (dtys : TriangTypes ls rs ctxs) -> (k : Kind) -> Ty (ls, k, rs) -> Value {ls, rs} gn k dn -> Type where
  YesV  : (t : Value {k} (gn, gty) ty (dn, dty)) -> CheckV gn dn dty k ty (forgetValue t)

data CheckT : (gn, dn : Ctx1 (String, Kind) (ls, rs)) -> (dtys : TriangTypes ls rs ctxs) -> (k : Kind) -> Ty (ls, k, rs) -> Term {ls, rs} gn k dn -> Type where
  YesT  : (t : Term {k} (gn, gty) ty (dn, dty)) -> CheckT gn dn dty k ty (forgetTerm t)

data SynthC : (gn, dn : Ctx1 (String, Kind) (ls, rs)) -> (dtys : TriangTypes ls rs ctxs) -> (k : Kind) -> Match {ls, rs} gn k dn -> Type where
  YesM : (ty : Ty (ls, k, rs)) -> (t : CoTerm {ls, rs} (gn, gty) ty (dn, dty)) -> SynthC {ls, rs} gn dn dty k (forgetMatch t)

data CheckCmd : (gn, dn : Ctx1 (String, Kind) (ls, rs)) -> (dtys : TriangTypes ls rs ctxs) -> (k : Kind) -> Cmd k gn dn -> Type where
  YesC : {gn : Ctx1 (String, Kind) (ls, rs)} -> {gty : TriangTypes ls rs gn} -> (c : Cmd {ls, rs} k (gn, gty) (dn, dty)) -> CheckCmd gn dn dty k (forgetCmd c)

mutual
  checkCmd : (gn, dn : Ctx1 (String, Kind) (ls, rs)) -> (dtys : TriangTypes ls rs ctxs) -> (k : Kind) -> (c : Cmd k gn dn) -> Either String (CheckCmd gn dn dtys k c)

  checkT : (gn, dn : Ctx1 (String, Kind) (ls, rs)) -> (dtys : TriangTypes ls rs ctxs) -> (k : Kind) -> (ty : Ty (ls, k, rs)) -> (t : Term {ls, rs} gn k dn) -> Either String (CheckT gn dn dtys k ty t)
  checkT gn dn dtys k ty (Val x) = ?tys_0
  checkT gn dn dtys k ty (Mu s cm) with (checkCmd gn ((s, k)::dn) (Cons2 s ty dtys) k cm)
    checkT gn dn dtys k ty (Mu s cm) | (Left x) = Left x
    checkT gn dn dtys k ty (Mu s (forgetCmd c)) | (Right (YesC c)) = Right $ YesT (Mu s c)

  checkV : (gn, dn : Ctx1 (String, Kind) (ls, rs)) -> (dtys : TriangTypes ls rs ctxs) -> (k : Kind) -> (ty : Ty (ls, k, rs)) -> (t : Value {ls, rs} gn k dn) -> Either String (CheckV gn dn dtys k ty t)
  checkV gn dn dtys k ty (Pair x y) = ?vys_0
  checkV gn dn dtys k ty (Inl x) = ?vys_1
  checkV gn dn dtys k ty (Inr x) = ?vys_2
  checkV gn dn dtys k ty Triv = ?vys_3

  checkM : (gn, dn : Ctx1 (String, Kind) (ls, rs)) -> (dtys : TriangTypes ls rs ctxs) -> (k : Kind) -> (m : Match {ls, rs} gn k dn) -> Either String (SynthC gn dn dtys k m)
  checkM gn dn dtys k (Mut s cm) with (checkCmd ((s, k) :: gn) dn dtys k cm)
    checkM gn dn dtys k (Mut s cm) | (Left x) = Left x
    checkM gn dn dtys k (Mut s (forgetCmd c)) | (Right (YesC {gty=Cons2 s ty env} c)) =
      Right $ YesM ty (Mut s c)
