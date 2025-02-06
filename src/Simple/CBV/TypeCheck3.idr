import Simple.CBV.Ty
import Simple.CBV.Scoped
import Simple.CBV.TermNamed
import Data.Vect.Elem
import Data.Vect

---- Version with variable context carrying a Vect n (Maybe Ty)
-- this is for when the user supplies annotations
-- I think only the Var rule would change?
-- not 100% sure if this will work the way I want

forgetElem : Elem2 s ty gn gty -> Elem s gn
forgetElem Here = Here
forgetElem (There x) = There $ forgetElem x

mutual
  forgetCmd : Cmd (gn, gty) (dn, dty) -> Cmd gn dn
  forgetCmd (C x y) = C (forgetTerm x) (forgetMatch y)

  forgetTerm : Term (gn, gty) ty (dn, dty) -> Term gn dn
  forgetTerm (Val x) = Val $ forgetValue x
  forgetTerm (Mu s x) = Mu s $ forgetCmd x

  forgetValue : Value (gn, gty) ty (dn, dty) -> Value gn dn
  forgetValue (Var {s} x) = Var s $ forgetElem x
  forgetValue (Pair x y) = Pair (forgetValue x) (forgetValue y)
  forgetValue (Inl x) = Inl $ forgetValue x
  forgetValue (Inr x) = Inr $ forgetValue x
  forgetValue Triv = Triv

  forgetMatch : CoTerm (gn, gty) ty (dn, dty) -> CoTerm gn dn
  forgetMatch (CoVar {s} x) = CoVar s $ forgetElem x
  forgetMatch (Mut s x) = Mut s $ forgetCmd x
  forgetMatch (MatP l r c) = MatP l r (forgetCmd c)
  forgetMatch (MatS l r c1 c2) = MatS l r (forgetCmd c1) (forgetCmd c2)

-- Version of type-checker where both contexts have types

data CheckV : (gn : Names n) -> (dn : Names m) -> (dtys : Vect m Ty) -> Ty -> Value gn dn -> Type where
  YesV  : (t : Value (gn, gty) ty (dn, dty)) -> CheckV gn dn dty ty (forgetValue t)

data CheckT :  (gn : Names n) -> (dn : Names m) -> (dtys : Vect m Ty) -> Ty -> Term gn dn -> Type where
  YesT  : (t : Term (gn, gty) ty (dn, dty)) -> CheckT gn dn dty ty (forgetTerm t)

data SynthC : (gn : Names n) -> (dn : Names m) -> (dtys : Vect m Ty) -> CoTerm gn dn -> Type where
  YesM : (ty : Ty) -> (t : CoTerm (gn, gty) ty (dn, dty)) -> SynthC gn dn dty (forgetMatch t)

data CheckCmd : (gn : Names n) -> (dn : Names m) -> (dtys : Vect m Ty) -> Cmd gn dn -> Type where
  YesC : {gn : Names n} -> {gty : Vect n Ty} -> (c : Cmd (gn, gty) (dn, dty)) -> CheckCmd gn dn dty (forgetCmd c)

mutual
  checkCmd : (gn : Names n) -> (gtys : Vect n (Maybe Ty)) -> (dn : Names m) -> (dtys : Vect m Ty) -> (c : Cmd gn dn) -> Either String (CheckCmd gn dn dtys c)
  checkCmd gn gtys dn dtys (C x y) with (checkCoTerm gn gtys dn dtys y)
    checkCmd gn gtys dn dtys (C x y) | (Left z) = Left z
    checkCmd gn gtys dn dtys (C x (forgetMatch y)) | (Right (YesM ty y)) with (checkT gn gtys dn dtys ty x)
      checkCmd gn gtys dn dtys (C x (forgetMatch y)) | (Right (YesM ty y)) | (Left err) = Left err
      checkCmd gn gtys dn dtys (C (forgetTerm x) (forgetMatch y)) | (Right (YesM ty y)) | (Right (YesT x)) =
        ?xsa --TODO: also needs covers. Right $ YesC $ C x y

  checkT : (gn : Names n) -> (gtys : Vect n (Maybe Ty)) -> (dn : Names m) -> (dtys : Vect m Ty) -> (ty : Ty) -> (t : Term gn dn) -> Either String (CheckT gn dn dtys ty t)
  checkT gn gtys dn dtys ty (Val v) with (checkV gn gtys dn dtys ty v)
    checkT gn gtys dn dtys ty (Val (forgetValue t)) | Right (YesV t) = Right $ YesT (Val t)
    checkT gn gtys dn dtys ty (Val t) | Left err = Left err
  checkT gn gtys dn dtys ty (Mu s cm) with (checkCmd gn gtys (s::dn) (ty::dtys) cm)
    checkT gn gtys dn dtys ty (Mu s (forgetCmd cm)) | Right (YesC cm) = Right $ YesT (Mu s cm)
    checkT gn gtys dn dtys ty (Mu s cm) | Left err = Left err

  checkV : (gn : Names n) -> (gtys : Vect n (Maybe Ty)) -> (dn : Names m) -> (dtys : Vect m Ty) -> (ty : Ty) -> (t : Value gn dn) -> Either String (CheckV gn dn dtys ty t)
  checkV gn gtys dn dtys ty (Var s x)  = ?wx_1
  checkV gn gtys dn dtys (Ten tya tyb) (Pair a b) with (checkV gn gtys dn dtys tya a, checkV gn gtys dn dtys tyb b)
    checkV gn gtys dn dtys (Ten tya tyb) (Pair (forgetValue a) (forgetValue b)) | (Right (YesV a), Right (YesV b)) =
      Right $ ?broken --TODO: this needs covers again. `YesV (Pair a b)`
    checkV gn gtys dn dtys (Ten tya tyb) (Pair a b) | (Left err, _) = Left err
    checkV gn gtys dn dtys (Ten tya tyb) (Pair a b) | (_, Left err) = Left err
  checkV gn gtys dn dtys _ (Pair x y) = Left "err"
  checkV gn gtys dn dtys (Sum tya tyb) (Inl x) with (checkV gn gtys dn dtys tya x)
    checkV gn gtys dn dtys (Sum tya tyb) (Inl (forgetValue t)) | Right (YesV t) =
      Right $ YesV (Inl t)
    checkV gn gtys dn dtys (Sum tya tyb) (Inl t) | Left err = Left err
  checkV gn gtys dn dtys _ (Inl x) = Left "err"
  checkV gn gtys dn dtys (Sum tya tyb) (Inr x) with (checkV gn gtys dn dtys tyb x)
    checkV gn gtys dn dtys (Sum tya tyb) (Inr (forgetValue t)) | Right (YesV t) =
      Right $ YesV (Inr t)
    checkV gn gtys dn dtys (Sum tya tyb) (Inr t) | Left err = Left err
  checkV gn gtys dn dtys _ (Inr x) = Left "err"
  checkV gn gtys dn dtys One Triv = Right $ YesV {gty= ?fx} Triv -- TODO: this wants to be []
  checkV gn gtys dn dtys _ Triv = Left $ "Error"

  checkCoTerm : (gn : Names n) -> (gtys : Vect n (Maybe Ty)) -> (dn : Names m) -> (dtys : Vect m Ty) -> (m : CoTerm gn dn) -> Either String (SynthC gn dn dtys m)
  checkCoTerm gn gtys dn dtys (CoVar s x) = ?wx000_0
  checkCoTerm gn gtys dn dtys (Mut s cm) with (checkCmd (s::gn) (Nothing::gtys) dn dtys cm)
    checkCoTerm gn gtys dn dtys (Mut s (forgetCmd c)) | Right (YesC {gty=a::gs} c) =
      Right $ YesM a (Mut s c)
    checkCoTerm gn gtys dn dtys (Mut s c) | Left err = Left err
  checkCoTerm gn gtys dn dtys (MatP l r cm) with (checkCmd (l::r::gn) (Nothing::Nothing::gtys) dn dtys cm)
    checkCoTerm gn gtys dn dtys (MatP l r (forgetCmd c)) | Right (YesC {gty=a::b::gs} c) =
      Right $ YesM (Ten a b) (MatP l r c)
    checkCoTerm gn gtys dn dtys (MatP l r c) | Left err = Left err

  checkCoTerm gn gtys dn dtys (MatS l r cm1 cm2) with (checkCmd (l::gn) (Nothing::gtys) dn dtys cm1, checkCmd (r::gn) (Nothing::gtys) dn dtys cm2)
    checkCoTerm gn gtys dn dtys (MatS l r (forgetCmd c1) (forgetCmd c2)) | (Right (YesC {gty=a::gs} c1), Right (YesC {gty=b::gs'} c2)) =
      ?whats  -- this one needs covers to make sure that gs and gs' recombine into gn
    checkCoTerm gn gtys dn dtys (MatS l r c1 c2) | (Left err, _) = Left err
    checkCoTerm gn gtys dn dtys (MatS l r c1 c2) | (_, Left err) = Left err
