import ExpSubst.Polymorphic.Polar.TermTyped3

import ExpSubst.Polymorphic.Polar.Kind
import Data.List.Elem
import ExpSubst.Polymorphic.Polar.Ctx
import ExpSubst.Polymorphic.Polar.Scoped3 as Scoped

-- Using records and removing redundant ctx

mutual
  forgetCmd : Cmd k ls rs (Ctx gn dn) tys -> Scoped.Cmd {ls, rs} k (Ctx gn dn)
  forgetCmd (C {k} x y) = C (forgetTerm {k} x) (forgetMatch {k} y)

  forgetTerm : Term {k} ls rs (Ctx gn dn) tys ty -> Term {ls, rs} k (Ctx gn dn)
  forgetTerm (Val x) = Val $ forgetValue x
  forgetTerm (Mu s x) = Mu s $ forgetCmd x

  forgetValue : Value {k} ls rs (Ctx gn dn) tys ty -> Value {ls, rs} k (Ctx gn dn)
  forgetValue (Pair x y) = Pair (forgetValue x) (forgetValue y)
  forgetValue (Inl x) = Inl $ forgetValue x
  forgetValue (Inr x) = Inr $ forgetValue x
  forgetValue Triv = Triv
  forgetValue (In _ v) = In $ forgetValue v

  forgetMatch : CoTerm {k} ls rs (Ctx gn dn) tys ty -> Match {ls, rs} k (Ctx gn dn)
--  forgetMatch (CoVar {s} x) = CoVar s $ forgetElem x
  forgetMatch (Mut s x) = Mut s $ forgetCmd x
--  forgetMatch (MatP l r c) = MatP l r (forgetCmd c)
--  forgetMatch (MatS l r c1 c2) = MatS l r (forgetCmd c1) (forgetCmd c2)
  forgetMatch (Iter _) = ?forgetMatch_missing_case_1
  forgetMatch (IterAlg _) = ?forgetMatch_missing_case_2
  forgetMatch (Unpack _) = ?forgestMatch_missing_case_1


data CheckV : (gndn : DoubleCtx ls rs) -> (dtys : TriangTypes ls rs gndn.ctx1d) -> (k : Kind) -> Ty (ls, k, rs) -> Value {ls, rs} k gndn -> Type where
  YesV : (t : Value ls rs (Ctx gn dn) (gtys, dtys) ty)
      -> CheckV (Ctx gn dn) dtys k ty (forgetValue t)

data CheckT : (gndn : DoubleCtx ls rs) -> (dtys : TriangTypes ls rs gndn.ctx1d) -> (k : Kind) -> Ty (ls, k, rs) -> Term {ls, rs} k gndn -> Type where
  YesT : (t : Term ls rs (Ctx gn dn) (gtys, dtys) ty)
      -> CheckT (Ctx gn dn) dtys k ty (forgetTerm t)

data SynthC : (gndn : DoubleCtx ls rs) -> (dtys : TriangTypes ls rs gndn.ctx1d) -> (k : Kind) -> Match {ls, rs} k gndn -> Type where
  YesM : {gtys : TriangTypes ls rs gn} -> (ty : Ty (ls, k, rs))
      -> (t : CoTerm ls rs (Ctx gn dn) (gtys, dtys) ty) -> SynthC {ls, rs} (Ctx gn dn) dtys k (forgetMatch t)

data CheckCmd : (gndn : DoubleCtx ls rs) -> (dtys : TriangTypes ls rs gndn.ctx1d) -> (k : Kind) -> Cmd k dndn -> Type where
  YesC : {gtys : TriangTypes ls rs gn} -> (c : Cmd k ls rs (Ctx gn dn) (gtys, dtys)) -> CheckCmd (Ctx gn dn) dtys k (forgetCmd c)

mutual
  checkCmd : (gndn : DoubleCtx ls rs) -> (dtys : TriangTypes ls rs gndn.ctx1d) -> (k : Kind)
          -> (c : Cmd k dndn) -> Either String (CheckCmd gndn dtys k c)
  checkCmd (Ctx gn dn) dtys k (C t m) = ?checkCmd_rhs_0

  checkT : (gndn : DoubleCtx ls rs) -> (dtys : TriangTypes ls rs gndn.ctx1d) -> (k : Kind)
          -> (ty : Ty (ls, k, rs)) -> (t : Term k {ls, rs} gndn) -> Either String (CheckT gndn dtys k ty t)
  checkT (Ctx gn dn) dtys k ty (Val x) = ?tys_0
  checkT (Ctx gn dn) dtys k ty (Mu s cm) with (checkCmd (Ctx gn ((s, k)::dn)) (Cons2 s ty dtys) k cm)
    checkT (Ctx gn dn) dtys k ty (Mu s cm) | (Left x) = Left x
    checkT (Ctx gn dn) dtys k ty (Mu s (forgetCmd c)) | (Right (YesC c)) = Right $ YesT (Mu s c)

  checkV : (gndn : DoubleCtx ls rs) -> (dtys : TriangTypes ls rs gndn.ctx1d) -> (k : Kind)
          -> (ty : Ty (ls, k, rs)) -> (t : Value {ls, rs} k gndn) -> Either String (CheckV gndn dtys k ty t)
  checkV (Ctx gn dn) dtys k ty (Pair x y) = ?vys_0
  checkV (Ctx gn dn) dtys k ty (Inl x) = ?vys_1
  checkV (Ctx gn dn) dtys k ty (Inr x) = ?vys_2
  checkV (Ctx gn dn) dtys k ty Triv = ?vys_3
  checkV (Ctx gn dn) dtys k ty (In _) = ?checkV_missing_case_1
  checkV (Ctx gn dn) dtys k ty (Pack _ _) = ?checkV_missing_case_2

  checkM : (gndn : DoubleCtx ls rs) -> (dtys : TriangTypes ls rs gndn.ctx1d) -> (k : Kind)
          -> (m : Match {ls, rs} k gndn) -> Either String (SynthC gndn dtys k m)
  checkM (Ctx gn dn) dtys k (Mut s cm) with (checkCmd (Ctx ((s, k) :: gn) dn) dtys k cm)
    checkM (Ctx gn dn) dtys k (Mut s cm) | (Left x) = Left x
    checkM (Ctx gn dn) dtys k (Mut s (forgetCmd c)) | (Right (YesC {gtys=Cons2 s ty env} c)) =
      Right $ YesM ty (Mut s c)
  checkM (Ctx gn dn) _ _ (MatP _ _ _) = ?checkM_missing_case_1
  checkM (Ctx gn dn) _ _ (Unpack _ _ _) = ?checkM_missing_case_2
  checkM (Ctx gn dn) _ _ (Iter _) = ?checkM_missing_case_3
  checkM (Ctx gn dn) _ _ (MatS _ _ _ _) = ?checkM_missings_case_1
