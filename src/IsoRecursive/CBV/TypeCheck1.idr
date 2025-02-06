import IsoRecursive.CBV.TermNamed
import IsoRecursive.CBV.Scoped as Scoped
import Data.Vect.Elem
import Data.Vect
import Data.Vect.Quantifiers

-- Continued from Simple.CBV.TypeCheck2

mutual
  forgetCmd : Cmd (gn, gty) (dn, dty) -> Scoped.Cmd gn dn
  forgetCmd (C x y) = C (forgetTerm x) (forgetMatch y)

  forgetTerm : Term (gn, gty) ty (dn, dty) -> Term gn dn
  forgetTerm (Val x) = Val $ forgetValue x
  forgetTerm (Mu s x) = Mu s $ forgetCmd x

  forgetValue : Value (gn, gty) ty (dn, dty) -> Value gn dn
--  forgetValue (Var {s} x) = Var s $ forgetElem x
  forgetValue (Pair x y) = Pair (forgetValue x) (forgetValue y)
  forgetValue (Inl x) = Inl $ forgetValue x
  forgetValue (Inr x) = Inr $ forgetValue x
  forgetValue Triv = Triv
  forgetValue (In x) = ?needSubst --In $ forgetValue x

  forgetMatch : CoTerm (gn, gty) ty (dn, dty) -> CoTerm gn dn
--  forgetMatch (CoVar {s} x) = CoVar s $ forgetElem x
  forgetMatch (Mut s x) = Mut s $ forgetCmd x
--  forgetMatch (MatP l r c) = MatP l r (forgetCmd c)
--  forgetMatch (MatS l r c1 c2) = MatS l r (forgetCmd c1) (forgetCmd c2)

data CheckV : (gn : Names n) -> (dn : Names m) -> (dtys : All {n=m} Ty ns) -> Ty (a, b) -> Value gn dn -> Type where
  YesV  : (t : Value (gn, gty) ty (dn, dty)) -> CheckV gn dn dty ty (forgetValue t)

data CheckT :  (gn : Names n) -> (dn : Names m) -> (dtys : All {n=m} Ty ns) -> Ty (a, b)-> Term gn dn -> Type where
  YesT  : (t : Term (gn, gty) ty (dn, dty)) -> CheckT gn dn dty ty (forgetTerm t)

data SynthC : (gn : Names n) -> (dn : Names m) -> (dtys : All {n=m} Ty ns) -> CoTerm gn dn -> Type where
  YesM : (ty : Ty (a, b)) -> (t : CoTerm {n, ns, m, ms} (gn, gty) ty (dn, dty)) -> SynthC gn dn dty (forgetMatch t)

data CheckCmd : (gn : Names n) -> (dn : Names m) -> (dtys : All {n=m} Ty ns) -> Cmd gn dn -> Type where
  YesC : {gn : Names n} -> {ns : Vect n (Ctx, Ctx)} -> {gty : All {n} Ty ns} -> (c : Cmd {n, ns, m, ms} (gn, gty) (dn, dty)) -> CheckCmd gn dn dty (forgetCmd c)

mutual
  checkCmd : (gn : Names n) -> (dn : Names m) -> (dtys : All {n=m} Ty ns) -> (c : Cmd gn dn) -> Either String (CheckCmd gn dn dtys c)

  checkT : (gn : Names n) -> (dn : Names m) -> (dtys : All {n=m} Ty ns) -> (ty : Ty (a, b)) -> (t : Term gn dn) -> Either String (CheckT gn dn dtys ty t)
  checkT gn dn dtys ty (Val x) = ?xasl_0
  checkT gn dn dtys ty (Mu s cm) with (checkCmd gn (s::dn) (ty::dtys) cm)
    checkT gn dn dtys ty (Mu s cm) | (Left x) = Left x
    checkT gn dn dtys ty (Mu s (forgetCmd c)) | (Right (YesC c)) = Right $ YesT (Mu s c)

  checkV : (gn : Names n) -> (dn : Names m) -> (dtys : All {n=m} Ty ns) -> (ty : Ty (a, b)) -> (t : Value gn dn) -> Either String (CheckV gn dn dtys ty t)

  checkCoTerm : (gn : Names n) -> (dn : Names m) -> (dtys : All {n=m} Ty ns) -> (m : CoTerm gn dn) -> Either String (SynthC gn dn dtys m)
  checkCoTerm gn dn dtys (CoVar s x) = ?csmas_0
  checkCoTerm gn dn dtys (Mut s cm) with (checkCmd (s::gn) dn dtys cm)
    checkCoTerm gn dn dtys (Mut s (forgetCmd c)) | Right (YesC {ns=(v,z)::xs, gty=a::gs} c) =
      Right $ YesM a (Mut s c)
    checkCoTerm gn dn dtys (Mut s c) | Left err = Left err
  checkCoTerm gn dn dtys (MatP l r x) = ?csmas_2
  checkCoTerm gn dn dtys (MatS l r x y) = ?csmas_3