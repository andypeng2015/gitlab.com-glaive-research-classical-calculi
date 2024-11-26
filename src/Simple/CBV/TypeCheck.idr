module Simple.CBV.TypeCheck

import Simple.CBV.Ty 
import Simple.CBV.Ctx
import Simple.CBV.Term
import Simple.CBV.Raw
import Decidable.Equality

-- TODO: Bidirectionalize
-- 8.3.1 Typing Values: https://arxiv.org/pdf/1908.05839
-- simple notes: https://web.archive.org/web/20201126211112/https://research.cs.queensu.ca/home/
-- recursive types: https://www.cs.cmu.edu/~fp/courses/15312-f04/handouts/15-bidirectional.pdf
-- annotations at redexes: https://www.cs.cmu.edu/~fp/courses/15312-f04/handouts/15-bidirectional.pdf
--- more on annotations: https://arxiv.org/pdf/1908.05839
-- polymorphism : https://gist.github.com/aradarbel10/2e4cc8671ae7d366a1edf2da038d1403
-- Complete and easy bidi checking: https://gist.github.com/lexi-lambda/287dc8513f6a20424457b9d3eda5026a
--- follow-up: https://research.cs.queensu.ca/home/jana/papers/gadts/Dunfield19_existential-indexed.pdf
-- equality using diagonals: https://www.reddit.com/r/Idris/comments/keyki6/decidable_equality_with_many_dataconstructors/?share_id=Pd1rZbxynEnOhZ3eQTH26&utm_content=1&utm_medium=ios_app&utm_name=ioscss&utm_source=share&utm_term=1

-- paper on case statements: https://www.cl.cam.ac.uk/~nk480/pattern-popl09.pdf 

mutual
  forget : Cmd g t -> Raw.Cmd  
  forget (C x y) = C (forgetTerm x) (forgetCoTerm y)
  forget (Let {a} s x y) = Let (s, a) (forget x) (forget y)

  forgetTerm : Term g a d -> Raw.Term 
  forgetTerm (Val x) = Val $ forgetValue x
  forgetTerm (Mu s {a} x) = Mu (s, a) $ forget x 

  forgetValue : Value g a d -> Raw.Value 
  forgetValue (Var {a} s x) = Var (s, a)  
  forgetValue (Pair x y) = Pair (forgetValue x) (forgetValue y)
  forgetValue (Inl {x, y} a) = Inl x $ forgetValue a
  forgetValue (Inr {x, y} a) = Inl y $ forgetValue a
  forgetValue (Lam s t {a, b} x) = Lam (s, a) (t, b) $ forget x  
  forgetValue (FixV {a} s x) = FixV (s, a) $ forget x 
  forgetValue (In {n, f} x) = In {n} f $ forgetValue x
  forgetValue Triv = Triv 

  forgetCoTerm : CoTerm g a d -> Raw.CoTerm 
  forgetCoTerm (CoVar {a} s x) = CoVar (s, a) 
  forgetCoTerm (Empty {a}) = Empty a 
  forgetCoTerm (Mut s {a} x) = Mut (s, a) $ forget x  
  forgetCoTerm (MatP {x,y} a b c) = MatP (a, x) (b, y) $ forget c 
  forgetCoTerm (MatS {x,y} a b c1 c2) = MatS (a, x) (b, y) (forget c1) (forget c2)
  forgetCoTerm (AppC x y) = AppC (forgetValue x) (forgetCoTerm y) 
  forgetCoTerm (Out {f} x) = Out f $ forget x 

data NamedCtx : Type where 
  Nil : NamedCtx 
  (::) : (String, Ty n) -> NamedCtx -> NamedCtx

forgetNames : NamedCtx -> Ctx 
forgetNames [] = []
forgetNames ((n, ty) :: xs) = (ty :: forgetNames xs)

data Check : (g, d : Ctx) -> Raw.Cmd -> Type where
  Yes : (c : Term.Cmd g d) -> Check g d (forget c)
  No  : {e : Raw.Cmd} -> Check g d e

data CheckVal : (g, d : Ctx) -> Raw.Value -> Type where
  YesV : {n : Nat} -> (ty : Ty n) -> (v : Value g ty d) -> CheckVal g d (forgetValue v)
  NoV  : {e : Raw.Value} -> CheckVal g d e

data CheckTerm : (g, d : Ctx) -> Raw.Term -> Type where
  YesT : (n : Nat) -> (ty : Ty n) -> (t : Term g ty d) -> CheckTerm g d (forgetTerm t)
  NoT  : {e : Raw.Term} -> CheckTerm g d e

data CheckCoTerm : (g, d : Ctx) -> Raw.CoTerm -> Type where
  YesC : (n : Nat) -> (ty : Ty n) -> (t : CoTerm g ty d) -> CheckCoTerm g d (forgetCoTerm t)
  NoC  : {e : Raw.CoTerm} -> CheckCoTerm g d e

mutual
  check : (g, d : NamedCtx) -> (c : Raw.Cmd) -> Check (forgetNames g) (forgetNames d) c
  check g d (C t c) with (checkTerm g d t, checkCoTerm g d c)
    check g d (C (forgetTerm x) (forgetCoTerm y)) | ((YesT n ty x), (YesC n' ty' y)) with (decEq n n') 
      check g d (C (forgetTerm x) (forgetCoTerm y)) | ((YesT n ty x), (YesC n' ty' y)) | (No contra) = No
      check g d (C (forgetTerm x) (forgetCoTerm y)) | ((YesT n ty x), (YesC n ty' y)) | (Yes Refl) with (decEq ty ty')
        check g d (C (forgetTerm x) (forgetCoTerm y)) | ((YesT n ty x), (YesC n ty y)) | (Yes Refl) | (Yes Refl) = Yes $ C {a=ty} x y 
        check g d (C (forgetTerm x) (forgetCoTerm y)) | ((YesT n ty x), (YesC n ty' y)) | (Yes Refl) | (No contra) = No 
    check g d (C t c) | (_, _) = No
  check g d (Let s x y) = ?check_rhs_1

  checkValue : (g, d : NamedCtx) -> (v : Raw.Value) -> CheckVal (forgetNames g) (forgetNames d) v
  checkValue g d (Var (n, t)) = ?checkValue_rhs_ss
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
  checkValue g d (In {n} ty x) with (checkValue g d x) 
    checkValue g d (In {n} ty (forgetValue v)) | (YesV {n=n1} ty' v) with (decEq n n1)  -- do we need to check Ns here?
      checkValue g d (In {n = n} ty (forgetValue v)) | (YesV {n} ty' v) | (Yes Refl) with (decEq ty' ((subst1t ty (Fix ty))))
        checkValue g d (In {n = n} ty (forgetValue v)) | (YesV {n = n} (subst1t ty (Fix ty)) v) | (Yes Refl) | (Yes Refl) = YesV (Fix ty) (In v) 
        checkValue g d (In {n = n} ty (forgetValue v)) | (YesV {n = n} ty' v) | (Yes Refl) | (No _) = NoV 
      checkValue g d (In {n = n} ty (forgetValue v)) | (YesV {n=n1} ty' v) | (No _) = NoV
    checkValue g d (In ty x) | NoV = NoV

  checkTerm : (g, d : NamedCtx) -> (t : Raw.Term) -> CheckTerm (forgetNames g) (forgetNames d) t
  checkTerm g d (Val v) with (checkValue g d v)
    checkTerm g d (Val (forgetValue x)) | (YesV {n} ty x) = ?x0_0 
    checkTerm g d (Val v) | NoV = NoT 
  checkTerm g d (Mu {n} (s, ty) c) with (check g ((s, ty) :: d) c)
      checkTerm g d (Mu {n} (s, ty) (forget x)) | (Yes x) = YesT n ty (Mu s x) 
      checkTerm g d (Mu {n} (s, ty) c) | No = NoT 
  
  checkCoTerm : (g, d : NamedCtx) -> (t : Raw.CoTerm) -> CheckCoTerm (forgetNames g) (forgetNames d) t
  checkCoTerm g d (CoVar a)       = ?checkCoTerm_rhs_0
  checkCoTerm g d (Empty {n} an) = YesC n an Empty
  checkCoTerm g d (Mut a x)      = ?checkCoTerm_rhs_2
  checkCoTerm g d (MatP x y z)   = ?checkCoTerm_rhs_3
  checkCoTerm g d (MatS x y z w) = ?checkCoTerm_rhs_4
  checkCoTerm g d (AppC x y)     = ?checkCoTerm_rhs_5
  checkCoTerm g d (Out a x)      = ?checkCoTerm_rhs_6
