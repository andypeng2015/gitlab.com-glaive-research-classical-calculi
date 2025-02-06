import Simple.CBV.Ty
import Simple.CBV.Scoped
import Simple.CBV.TermNamed
import Data.Vect.Elem
import Data.Vect

---- Version with unzipped list, current best
--- needs finishing all the holes
-- how to adapt to polymorphic calculi?
-- how to adapt to derivations - will the needed information still be preserved?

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

-- Version of type-checker that uses intrinsically-typed output
-- It looks like it's working
-- still need the var rules, but the rest looks ok

data CheckV : (gn : Names n) -> (dn : Names m) -> (dtys : Vect m Ty) -> Ty -> Value gn dn -> Type where
  YesV  : (t : Value (gn, gty) ty (dn, dty)) -> CheckV gn dn dty ty (forgetValue t)

data CheckT :  (gn : Names n) -> (dn : Names m) -> (dtys : Vect m Ty) -> Ty -> Term gn dn -> Type where
  YesT  : (t : Term (gn, gty) ty (dn, dty)) -> CheckT gn dn dty ty (forgetTerm t)

data SynthC : (gn : Names n) -> (dn : Names m) -> (dtys : Vect m Ty) -> CoTerm gn dn -> Type where
  YesM : (ty : Ty) -> (t : CoTerm (gn, gty) ty (dn, dty)) -> SynthC gn dn dty (forgetMatch t)

data CheckCmd : (gn : Names n) -> (dn : Names m) -> (dtys : Vect m Ty) -> Cmd gn dn -> Type where
  YesC : {gn : Names n} -> {gty : Vect n Ty} -> (c : Cmd (gn, gty) (dn, dty)) -> CheckCmd gn dn dty (forgetCmd c)

mutual
  checkCmd : (gn : Names n) -> (dn : Names m) -> (dtys : Vect m Ty) -> (c : Cmd gn dn) -> Either String (CheckCmd gn dn dtys c)
  checkCmd gn dn dtys (C x y) with (checkCoTerm gn dn dtys y)
    checkCmd gn dn dtys (C x y) | (Left z) = Left z
    checkCmd gn dn dtys (C x (forgetMatch y)) | (Right (YesM ty y)) with (checkT gn dn dtys ty x)
      checkCmd gn dn dtys (C x (forgetMatch y)) | (Right (YesM ty y)) | (Left err) = Left err
      checkCmd gn dn dtys (C (forgetTerm x) (forgetMatch y)) | (Right (YesM ty y)) | (Right (YesT x)) =
        ?xsa --TODO: also needs covers. Right $ YesC $ C x y

  checkT : (gn : Names n) -> (dn : Names m) -> (dtys : Vect m Ty) -> (ty : Ty) -> (t : Term gn dn) -> Either String (CheckT gn dn dtys ty t)
  checkT gn dn dtys ty (Val v) with (checkV gn dn dtys ty v)
    checkT gn dn dtys ty (Val (forgetValue t)) | Right (YesV t) = Right $ YesT (Val t)
    checkT gn dn dtys ty (Val t) | Left err = Left err
  checkT gn dn dtys ty (Mu s cm) with (checkCmd gn (s::dn) (ty::dtys) cm)
    checkT gn dn dtys ty (Mu s (forgetCmd cm)) | Right (YesC cm) = Right $ YesT (Mu s cm)
    checkT gn dn dtys ty (Mu s cm) | Left err = Left err

  checkV : (gn : Names n) -> (dn : Names m) -> (dtys : Vect m Ty) -> (ty : Ty) -> (t : Value gn dn) -> Either String (CheckV gn dn dtys ty t)
  checkV gn dn dtys ty (Var s x) = ?wx_1 -- TODO: this needed to somehow be a singleton
  checkV gn dn dtys (Ten tya tyb) (Pair a b) with (checkV gn dn dtys tya a, checkV gn  dn dtys tyb b)
    checkV gn dn dtys (Ten tya tyb) (Pair (forgetValue a) (forgetValue b)) | (Right (YesV a), Right (YesV b)) =
      Right $ ?broken --TODO: this needs covers again. `YesV (Pair a b)`
    checkV gn dn dtys (Ten tya tyb) (Pair a b) | (Left err, _) = Left err
    checkV gn dn dtys (Ten tya tyb) (Pair a b) | (_, Left err) = Left err
  checkV gn  dn dtys _ (Pair x y) = Left "err"
  checkV gn dn dtys (Sum tya tyb) (Inl x) with (checkV gn dn dtys tya x)
    checkV gn dn dtys (Sum tya tyb) (Inl (forgetValue t)) | Right (YesV t) =
      Right $ YesV (Inl t)
    checkV gn dn dtys (Sum tya tyb) (Inl t) | Left err = Left err
  checkV gn dn dtys _ (Inl x) = Left "Type mismatch"
  checkV gn dn dtys (Sum tya tyb) (Inr x) with (checkV gn dn dtys tyb x)
    checkV gn dn dtys (Sum tya tyb) (Inr (forgetValue t)) | Right (YesV t) =
      Right $ YesV (Inr t)
    checkV gn dn dtys (Sum tya tyb) (Inr t) | Left err = Left err
  checkV gn dn dtys _ (Inr x) = Left "Type mismatch"
  checkV gn dn dtys One Triv = Right $ YesV {gty = ?x} Triv -- TODO: this wants to be []
  checkV gn dn dtys _ Triv = Left $ "Error"

  checkCoTerm : (gn : Names n) -> (dn : Names m) -> (dtys : Vect m Ty) -> (m : CoTerm gn dn) -> Either String (SynthC gn dn dtys m)
  checkCoTerm gn dn dtys (CoVar s x) = ?wx000_0 -- TODO: i think this is just a findElem
  checkCoTerm gn dn dtys (Mut s cm) with (checkCmd (s::gn) dn dtys cm)
    checkCoTerm gn dn dtys (Mut s (forgetCmd c)) | Right (YesC {gty=a::gs} c) =
      Right $ YesM a (Mut s c)
    checkCoTerm gn dn dtys (Mut s c) | Left err = Left err
  checkCoTerm gn dn dtys (MatP l r cm) with (checkCmd (l::r::gn) dn dtys cm)
    checkCoTerm gn dn dtys (MatP l r (forgetCmd c)) | Right (YesC {gty=a::b::gs} c) =
      Right $ YesM (Ten a b) (MatP l r c)
    checkCoTerm gn dn dtys (MatP l r c) | Left err = Left err

  checkCoTerm gn dn dtys (MatS l r cm1 cm2) with (checkCmd (l::gn) dn dtys cm1, checkCmd (r::gn) dn dtys cm2)
    checkCoTerm gn dn dtys (MatS l r (forgetCmd c1) (forgetCmd c2)) | (Right (YesC {gty=a::gs} c1), Right (YesC {gty=b::gs'} c2)) =
      ?whats  -- TODO: this one needs covers to make sure that gs and gs' recombine into gn
    checkCoTerm gn dn dtys (MatS l r c1 c2) | (Left err, _) = Left err
    checkCoTerm gn dn dtys (MatS l r c1 c2) | (_, Left err) = Left err
