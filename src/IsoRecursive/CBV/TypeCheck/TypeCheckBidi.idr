import IsoRecursive.CBV.Ty 
import IsoRecursive.CBV.Ctx
import IsoRecursive.CBV.Raw
import IsoRecursive.CBV.Term
import Data.List.Elem 
import Decidable.Equality

-- p23, backwards bidi for linear pairs and functions: https://arxiv.org/pdf/1908.05839
-- 27, Noam: https://noamz.org/talks/TYPES.2015.05.18.pdf

data CheckV : (g, d : Ctx) -> (n : Nat) -> Ty n -> Value -> Type where
  OkV  : {0 ty : Ty n} -> (t : Value g ty d) -> CheckV g d n ty (forgetValue t)
  BadV : {e : Value} -> CheckV g d n t e

data CheckT : (g, d : Ctx) -> (n : Nat) -> Ty n -> Term -> Type where
  OkT  : {0 ty : Ty n} ->  (t : Term g ty d) -> CheckT g d n ty (forgetTerm t)
  BadT : {e : Term} -> CheckT g d n t e

data SynthC : (g, d : Ctx) -> CoTerm -> Type where 
  Yes : (n : Nat) -> (ty : Ty n) -> (t : CoTerm g ty d) -> SynthC g d (forgetCoTerm t) 
  No : {e : CoTerm} -> SynthC g d e 

data CheckCmd : (g, d : Ctx) -> Cmd -> Type where
  Win : (c : Cmd g d) -> CheckCmd g d (forget c)
  Stuck : {e : Cmd} -> CheckCmd g d e

index : (s : String) -> (xs : List (String, Ex)) -> Maybe (ty ** Elem (s, ty) xs)
index s [] = Nothing 
index s ((x, ty) :: xs) with (decEq s x) 
  index s ((s, ty) :: xs) | (Yes Refl) = Just $ (ty ** Here) 
  index s ((x, ty) :: xs) | (No contra) = case index s xs of 
    Nothing => Nothing 
    (Just ((ty ** prf))) => Just (ty ** There prf)

mutual
  checkCmd : (g, d : NamedCtx) -> (c : Cmd) -> CheckCmd (forgetNames g) (forgetNames d) c 
  checkCmd g d (C t c) with (infer g d c)
    checkCmd g d (C t (forgetCoTerm c')) | (Yes n ty c') with (checkT g d n ty t)
      checkCmd g d (C (forgetTerm t') (forgetCoTerm c')) | (Yes n ty c') | (OkT t') = Win $ C t' c'  
      checkCmd g d (C t (forgetCoTerm c')) | (Yes n ty c') | BadT = Stuck 
    checkCmd g d (C t c) | No = Stuck
  checkCmd g d (Let x y z) = ?asrs_1

  public export
  infer : (g, d : NamedCtx) -> (s : CoTerm) -> SynthC (forgetNames g) (forgetNames d) s
  infer g d (CoVar s)  = case index s d of 
    Just ((E {n} ty ** snd)) => ?xx --Yes n ty (CoVar $ forgetElem snd)
    Nothing => No
  infer g d Empty = ?infer_rhs_1
  infer g d (Mut s c) with (checkCmd (E s :: g) d c) 
    infer g d (Mut (s, E {n} t) (forget c)) | (Win c) = Yes n t (Mut s c) 
    infer g d (Mut x y) | Stuck = No 
  -- Cmd (E a::g) d -> CoTerm g a d
  infer g d (MatP n x y z)   = ?infer_rhs_3
  infer g d (MatS n x y z w) = ?infer_rhs_4
  infer g d (AppC x y)       = ?infer_rhs_5
  infer g d (Out t x)        = ?infer_rhs_6

  checkT : (g, d : NamedCtx) -> (n : Nat) -> (ty : Ty n) -> (t : Term) -> CheckT (forgetNames g) (forgetNames d) n ty t   
  checkT g d n ty (Val x) with (check g d n ty x)
    checkT g d n ty (Val (forgetValue t)) | (OkV t) = OkT (Val t) 
    checkT g d n ty (Val x) | BadV = BadT 
  checkT g d n ty (Mu s cm) with (checkCmd g ((s, E ty)::d) cm) 
    checkT g d n ty (Mu s (forget cm)) | (Win cm) = OkT (Mu s cm)
    checkT g d n ty (Mu s y) | Stuck = BadT 

  public export
  check : (g, d : NamedCtx) -> (n : Nat) -> (t : Ty n) -> (c : Value) -> CheckV (forgetNames g) (forgetNames d) n t c   
  check g d n t (Var s)  = case isElem (s, E t) g of 
    Yes prf => OkV (Var s (forgetElem prf))
    No _ => BadV
  check g d n (Ten l r) (Pair x y) with (check g d n l x, check g d n r y)
    check g d n (Ten l r) (Pair (forgetValue t) (forgetValue u)) | (OkV t, OkV u) = OkV (Pair t u) 
    check g d n (Ten l r) (Pair x y) | (_, _) = BadV
  check g d n (Sum l _) (Inl v) with (check g d n l v) 
    check g d n (Sum l _) (Inl (forgetValue t)) | (OkV t) = OkV (Inl t) 
    check g d n (Sum l _) (Inl v) | BadV = BadV 
  check g d n (Sum _ r) (Inr v) with (check g d n r v) 
    check g d n (Sum _ r) (Inr (forgetValue t)) | (OkV t) = OkV (Inr t) 
    check g d n (Sum _ r) (Inr v) | BadV = BadV 
  check g d n (Imp s t) (Lam a b x) = ?check_rhs_4
  check g d n t (FixV x y)          = ?check_rhs_5
  check g d n One Triv              = OkV Triv
  check g d n (Fix t) (In y) with (check g d n (subst1t t (Fix t)) y)
    check g d n (Fix t) (In (forgetValue x)) | (OkV x) = OkV (In x) 
    check g d n (Fix t) (In y) | BadV = BadV 
  check g d n t _ = BadV
