module Simple.CBV.TypeCheck

import Simple.CBV.Ty 
import Simple.CBV.Ctx
import Simple.CBV.Term
import Simple.CBV.Raw
import Decidable.Equality
import Control.Function

import Data.List.Elem 

mutual
  forget : Cmd g t -> Raw.Cmd  
  forget (C x y) = C (forgetTerm x) (forgetCoTerm y)
  forget (Let {a} s x y) = Let (s, a) (forget x) (forget y)

  forgetTerm : Term g a d -> Raw.Term 
  forgetTerm (Val x) = Val $ forgetValue x
  forgetTerm (Mu s {n, a} x) = Mu n (s, a) $ forget x 

  forgetValue : Value g a d -> Raw.Value 
  forgetValue (Var {n, a} s x) = Var n (s, a)  
  forgetValue (Pair x y) = Pair (forgetValue x) (forgetValue y)
  forgetValue (Inl {x, y} a) = Inl x $ forgetValue a
  forgetValue (Inr {x, y} a) = Inl y $ forgetValue a
  forgetValue (Lam s t {a, b} x) = Lam (s, a) (t, b) $ forget x  
  forgetValue (FixV {a} s x) = FixV (s, a) $ forget x 
  forgetValue (In {n, f} x) = In n f $ forgetValue x
  forgetValue Triv = Triv

  forgetCoTerm : CoTerm g a d -> Raw.CoTerm 
  forgetCoTerm (CoVar {n, a} s x) = CoVar n (s, a) 
  forgetCoTerm (Empty {n, a}) = Empty n a 
  forgetCoTerm (Mut s {a} x) = Mut (s, a) $ forget x  
  forgetCoTerm (MatP {n, x,y} a b c) = MatP n (a, x) (b, y) $ forget c 
  forgetCoTerm (MatS {n, x,y} a b c1 c2) = MatS n (a, x) (b, y) (forget c1) (forget c2)
  forgetCoTerm (AppC x y) = AppC (forgetValue x) (forgetCoTerm y) 
  forgetCoTerm (Out {f} x) = Out f $ forget x 

public export
Scope : Type 
Scope = Pair String (Ex Ty)

{n : Nat} -> Injective (E {n, f=Ty}) where
  injective Refl = Refl

DecEq (Ex Ty) where
  decEq (E {n=n1} x) (E {n=n2} y) with (decEq n1 n2)
    decEq (E {n=n1} x) (E {n=n1} y) | (Yes Refl) with (decEq x y)
      decEq (E {n=n1} y) (E {n=n1} x) | (Yes Refl) | prf = decEqCong prf 
    decEq (E {n=n1} x) (E {n=n2} y) | No con = No ?xl_1

public export
NamedCtx : Type 
NamedCtx = List Scope 

public export
forgetNames : NamedCtx -> Ctx 
forgetNames [] = []
forgetNames (sc :: xs) = snd sc :: forgetNames xs

public export
forgetElem : Elem s ctx -> Elem (snd s) (forgetNames ctx) 
forgetElem Here = Here
forgetElem (There z) = There $ forgetElem z

public export
data Check : (g, d : Ctx) -> Raw.Cmd -> Type where
  Yes : (c : Term.Cmd g d) -> Check g d (forget c)
  No  : {e : Raw.Cmd} -> Check g d e

public export
data CheckVal : (g, d : Ctx) -> Raw.Value -> Type where
  YesV : {n : Nat} -> (ty : Ty n) -> (v : Value g ty d) -> CheckVal g d (forgetValue v)
  NoV  : {e : Raw.Value} -> CheckVal g d e

public export
data CheckTerm : (g, d : Ctx) -> Raw.Term -> Type where
  YesT : (n : Nat) -> (ty : Ty n) -> (t : Term g ty d) -> CheckTerm g d (forgetTerm t)
  NoT  : {e : Raw.Term} -> CheckTerm g d e

public export
data CheckCoTerm : (g, d : Ctx) -> Raw.CoTerm -> Type where
  YesC : (n : Nat) -> (ty : Ty n) -> (t : CoTerm g ty d) -> CheckCoTerm g d (forgetCoTerm t)
  NoC  : {e : Raw.CoTerm} -> CheckCoTerm g d e

mutual
  public export
  check : (g, d : NamedCtx) -> (c : Raw.Cmd) -> Check (forgetNames g) (forgetNames d) c
  check g d (C t c) with (checkTerm g d t, checkCoTerm g d c)
    check g d (C (forgetTerm x) (forgetCoTerm y)) | ((YesT n ty x), (YesC n' ty' y)) with (decEq n n') 
      check g d (C (forgetTerm x) (forgetCoTerm y)) | ((YesT n ty x), (YesC n' ty' y)) | (No contra) = No
      check g d (C (forgetTerm x) (forgetCoTerm y)) | ((YesT n ty x), (YesC n ty' y)) | (Yes Refl) with (decEq ty ty')
        check g d (C (forgetTerm x) (forgetCoTerm y)) | ((YesT n ty x), (YesC n ty y)) | (Yes Refl) | (Yes Refl) = Yes $ C {a=ty} x y 
        check g d (C (forgetTerm x) (forgetCoTerm y)) | ((YesT n ty x), (YesC n ty' y)) | (Yes Refl) | (No contra) = No 
    check g d (C t c) | (_, _) = No
  check g d (Let s x y) = ?check_rhs_1

  public export
  checkValue : (g, d : NamedCtx) -> (v : Raw.Value) -> CheckVal (forgetNames g) (forgetNames d) v
  checkValue g d (Var n (s, t)) = case isElem (s, E t) g of 
    Yes prf => YesV {n} t (Var s (forgetElem prf))
    No _ => NoV
  checkValue g d (Pair x y) with (checkValue g d x, checkValue g d y) 
    checkValue g d (Pair (forgetValue v) (forgetValue v')) | ((YesV {n} ty v), (YesV {n=n'} ty' v')) = ?x000_0 
    checkValue g d (Pair x y) | (_, _) = NoV
  checkValue g d (Inl an x) with (checkValue g d x)
    checkValue g d (Inl an (forgetValue v)) | (YesV {n} ty v) = ?ass --YesV (Sum ty an) (Inl v)
    checkValue g d (Inl an x) | NoV = NoV
  checkValue g d (Inr an x) with (checkValue g d x)
    checkValue g d (Inr an (forgetValue v)) | (YesV {n} ty v) = ?x0001x_0
    checkValue g d (Inr an x) | NoV = NoV
  checkValue g d (Lam a b x) = ?checkValue_rhs_4
  checkValue g d (FixV a x) = ?checkValue_rhs_5
  checkValue g d Triv = YesV {n=0} One Triv
  checkValue g d (In n ty x) with (checkValue g d x) 
    checkValue g d (In n ty (forgetValue v)) | (YesV {n=n1} ty' v) with (decEq n n1) 
      checkValue g d (In n ty (forgetValue v)) | (YesV {n} ty' v) | (Yes Refl) with (decEq ty' ((subst1t ty (Fix ty))))
        checkValue g d (In n ty (forgetValue v)) | (YesV {n = n} (subst1t ty (Fix ty)) v) | (Yes Refl) | (Yes Refl) = YesV (Fix ty) (In v) 
        checkValue g d (In n ty (forgetValue v)) | (YesV {n = n} ty' v) | (Yes Refl) | (No _) = NoV 
      checkValue g d (In n ty (forgetValue v)) | (YesV {n=n1} ty' v) | (No _) = NoV
    checkValue g d (In n ty x) | NoV = NoV

  public export
  checkTerm : (g, d : NamedCtx) -> (t : Raw.Term) -> CheckTerm (forgetNames g) (forgetNames d) t
  checkTerm g d (Val v) with (checkValue g d v)
    checkTerm g d (Val (forgetValue x)) | (YesV {n} ty x) = YesT n ty (Val x) 
    checkTerm g d (Val v) | NoV = NoT 
  checkTerm g d (Mu n (s, ty) c) with (check g ((s, E ty) :: d) c)
      checkTerm g d (Mu n (s, ty) (forget x)) | (Yes x) = YesT n ty (Mu s x) 
      checkTerm g d (Mu n (s, ty) c) | No = NoT 
  
  public export
  checkCoTerm : (g, d : NamedCtx) -> (t : Raw.CoTerm) -> CheckCoTerm (forgetNames g) (forgetNames d) t
  checkCoTerm g d (CoVar n (s, t)) = case isElem (s, E t) d of 
    Yes prf => YesC n t (CoVar s (forgetElem prf))
    No _ => NoC
  checkCoTerm g d (Empty n an) = YesC n an Empty
  checkCoTerm g d (Mut a x) = ?checkCoTerm_rhs_2
  checkCoTerm g d (MatP n (l, dl) (r, dr) c) with (check ((l, E dl)::(r, E dr)::g) d c)
    checkCoTerm g d (MatP n (l, dl) (r, dr) (forget x)) | (Yes x) = YesC n (Ten dl dr) (MatP l r x)
    checkCoTerm g d (MatP n (l, dl) (r, dr) c) | No = NoC
  checkCoTerm g d (MatS n x y z w) = ?checkCoTerm_rhs_4
  checkCoTerm g d (AppC x y)       = ?checkCoTerm_rhs_5
  checkCoTerm g d (Out a x)        = ?checkCoTerm_rhs_6
