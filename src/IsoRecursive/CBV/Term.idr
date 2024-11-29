module IsoRecursive.CBV.Term

import IsoRecursive.CBV.Ty
import IsoRecursive.CBV.Ctx
import Data.Fin 
import Ctxs.Run 
import Data.List.Elem 
import Ctxs.Thin 

-- Iso-recursive types for System L
-- E is an existential wrapper to hide the scope of the type
mutual 
  public export
  data Cmd : Ctx -> Ctx -> Type where 
    C : {a : Ty n} -> Term g a d -> CoTerm g a d -> Cmd g d
    Let : {n : Nat} -> {a : Ty n} -> (s : String) -> Cmd g (E a::d) -> Cmd (E a::g) d -> Cmd g d

  public export
  data Term : Ctx -> Ty n -> Ctx -> Type where
    Val  : Value g a d -> Term g a d
    Mu   : {n : Nat} -> (s : String) -> {a : Ty n} -> Cmd g (E a::d) -> Term g a d

  public export
  data Value : Ctx -> Ty n -> Ctx -> Type where
    Var  : {n : Nat} -> (s : String) -> {a : Ty n} -> Elem (E a) g -> Value g a d
    Pair : Value g a d -> Value g b d -> Value g (Ten a b) d
    Inl : {x, y : Ty n} -> Value g x d -> Value g (Sum x y) d
    Inr : {x, y : Ty n} -> Value g y d -> Value g (Sum x y) d
    Lam  : (s, t : String) -> {n : Nat} -> {a, b : Ty n} -> Cmd (E a::g) (E b::d) -> Value g (Imp a b) d
    FixV : {n : Nat} -> (s : String) ->  {a : Ty n} -> Cmd (E a::g) (E a::d) -> Value g a d
    Triv : Value g One d 
    In   : {n : Nat} -> {f : Ty (S n)} -> Value g (subst1t f (Fix f)) d  -> Value g (Fix f) d

  public export
  data CoTerm : Ctx -> Ty n -> Ctx -> Type where
    CoVar : {n : Nat} -> {a : Ty n} -> (s : String) -> Elem (E a) d -> CoTerm g a d
    Empty : {n : Nat} -> {a : Ty n} -> CoTerm g a d
    Mut   : {n : Nat} -> (s : String) -> {a : Ty n} -> Cmd (E a::g) d -> CoTerm g a d
    MatP  : {n : Nat} -> (a, b : String) -> {x, y : Ty n} -> Cmd (E x :: E y::g) d -> CoTerm g (Ten x y) d
    MatS  : {n : Nat} -> (a, b : String) -> {x, y : Ty n} -> Cmd (E x::g) d -> Cmd (E y::g) d -> CoTerm g (Sum x y) d 
    AppC  : Value g a d -> CoTerm g b d -> CoTerm g (Imp a b) d
    Out   : {n : Nat} -> {f : Ty (S n)} -> Cmd (E (subst1t f (Fix f)) :: g) d -> CoTerm g (Fix f) d            

public export
data Env : Ctx -> Ctx -> Ctx -> Type where 
  NilV  : Env g [] d 
  ConsV : Env g g' d -> Value g a d -> Env g (E a::g') d 

public export
data CoEnv : Ctx -> Ctx -> Ctx -> Type where 
  NilC  : CoEnv g d [] 
  ConsC : CoEnv g d d' -> CoTerm g a d -> CoEnv g d (E a :: d') 

mutual
  export
  rename : Thin g g' -> Thin d d' -> Cmd g' d' -> Cmd g d 
  rename tht thc (C t c) 
    = C (renameTerm tht thc t) (renameCoTerm tht thc c) 
  rename tht thc (Let s t c) = 
    Let s (rename tht (Keep thc) t) (rename (Keep tht) thc c)

  export
  renameTerm : Thin g g' -> Thin d d' -> Term g' a d' -> Term g a d 
  renameTerm tht thc (Val v) = Val $ renameValue tht thc v
  renameTerm tht thc (Mu s c) = Mu s $ rename tht (Keep thc) c

  export
  renameValue : Thin g g' -> Thin d d' -> Value g' a d' -> Value g a d 
  renameValue tht thc (Var s x)    = Var s $ renVar tht x  
  renameValue tht thc (Pair x y) = Pair (renameValue tht thc x) (renameValue tht thc y) 
  renameValue tht thc (Inl x)    = Inl $ renameValue tht thc x
  renameValue tht thc (Inr x)    = Inr $ renameValue tht thc x 
  renameValue tht thc (Lam s t x)    = Lam s t $ rename (Keep tht) (Keep thc) x
  renameValue _ _ Triv = Triv
  renameValue tht thc (FixV s c) =  FixV s $ rename (Keep tht) (Keep thc) c
  renameValue tht thc (In v) = In $ renameValue tht thc v 

  renameCoTerm : Thin g g' -> Thin d d' -> CoTerm g' a d' -> CoTerm g a d 
  renameCoTerm tht thc (CoVar s x)  = CoVar s $ renVar thc x  
  renameCoTerm tht thc Empty      = Empty 
  renameCoTerm tht thc (Mut s x)    = Mut s $ rename (Keep tht) thc x  
  renameCoTerm tht thc (MatP a b x)   = MatP a b $ rename (Keep (Keep tht)) thc x 
  renameCoTerm tht thc (MatS a b x y) = MatS a b (rename (Keep tht) thc x) (rename (Keep tht) thc y) 
  renameCoTerm tht thc (AppC x y) = AppC (renameValue tht thc x) (renameCoTerm tht thc y)
  renameCoTerm tht thc (Out c) = Out $ rename (Keep tht) thc c

leftAct : {d : Ctx} -> Env g g' d -> Thin sig g -> Env sig g' d 
leftAct NilV env = NilV
leftAct (ConsV sig t) th = ConsV (leftAct sig th) (renameValue th ids t)

rightAct : {g : Ctx} -> CoEnv g d d' -> Thin sig d -> CoEnv g sig d' 
rightAct NilC env = NilC
rightAct (ConsC sig t) th = ConsC (rightAct sig th) (renameCoTerm ids th t)

dropS : {g, d : Ctx} -> Env g g' d -> Env (a :: g) g' d 
dropS sub = leftAct sub DropT 

keepS : {g, d : Ctx} -> {n : Nat} -> {a : Ty n} -> Env g g' d -> Env (E a :: g) (E a :: g') d 
keepS sub = ConsV (dropS sub) (Var "" Here)

dropC : {g, d : Ctx} -> CoEnv g d d' -> CoEnv g (a :: d) d' 
dropC sub = rightAct sub DropT 

keepC : {g, d : Ctx} -> {n : Nat} -> {a : Ty n} -> CoEnv g d d' -> CoEnv g (E a :: d) (E a :: d')
keepC env = ConsC (dropC env) (CoVar "" Here)

public export
wkL : {g, d : Ctx} -> Value g x d -> Value (y :: g) x d
wkL v = renameValue DropT ids v 

wkCL : {g, d : Ctx} -> CoTerm g x d -> CoTerm (y :: g) x d
wkCL v = renameCoTerm DropT ids v 

public export
wkVR : {g, d : Ctx} -> Value g x d -> Value g x (a::d)
wkVR v = renameValue ids DropT v 

wkR : {g, d : Ctx} -> Env g g' d -> Env g g' (v :: d)
wkR NilV = NilV
wkR (ConsV env v) = ConsV (wkR env) (renameValue ids DropT v)

wkRC : {g, d : Ctx} -> CoEnv g d d' -> CoEnv (v::g) d d'
wkRC NilC = NilC
wkRC (ConsC env v) = ConsC (wkRC env) (renameCoTerm DropT ids v)

public export
idSub : {g, d : Ctx} -> Env g g d 
idSub {g = []} = NilV 
idSub {g = (E {n} x :: xs)} = keepS $ idSub {g = xs} 

public export
idCoSub : {g, d : Ctx} -> CoEnv g d d 
idCoSub {d = []} = NilC 
idCoSub {d = (E x :: xs)} = keepC $ idCoSub {d = xs} 

public export
subVar : Env g g' d -> Elem (E a) g' -> Value g a d
subVar (ConsV x y) Here = y 
subVar (ConsV y z) (There x) = subVar y x  

public export
subCoVar : CoEnv g d d' -> Elem (E a) d' -> CoTerm g a d
subCoVar (ConsC x y) Here = y 
subCoVar (ConsC y z) (There x) = subCoVar y x 

mutual
  subst : {g, d, d', g' : Ctx} -> Env g g' d -> CoEnv g d d' -> Cmd g' d' -> Cmd g d
  subst subt subc (C t c) = C (substTerm subt subc t) (substCoTerm subt subc c) 
  subst subt subc (Let s c1 c2) = 
    Let s (subst (wkR subt) (keepC subc) c1) (subst (keepS subt) (wkRC subc) c2)

  substTerm : {g, d, d', g' : Ctx} -> {a : Ty n} -> Env g g' d -> CoEnv g d d' -> Term g' a d' -> Term g a d 
  substTerm subt subc (Val x) = Val $ substValue subt subc x  
  substTerm subt subc (Mu s x) 
    = Mu s $ subst (wkR subt) (keepC subc) x 

  substValue : {g, d, d', g' : Ctx} -> {a : Ty n} -> Env g g' d -> CoEnv g d d' -> Value g' a d' -> Value g a d
  substValue subt subc (Var s x)    = subVar subt x 
  substValue subt subc (Pair x y) = Pair (substValue subt subc x) (substValue subt subc y) 
  substValue subt subc (Inl x)    = Inl (substValue subt subc x)
  substValue subt subc (Inr x)    = Inr (substValue subt subc x) 
  substValue subt subc (Lam s t x)    = Lam s t $ subst (wkR (keepS subt)) (wkRC (keepC subc)) x
  substValue _ _ Triv = Triv
  substValue subt subc (FixV s c) = FixV s $ subst (wkR (keepS subt)) (wkRC (keepC subc)) c
  substValue subt subc (In v) = In $ substValue  subt subc v

  substCoTerm : {g, d, d', g' : Ctx} -> {a : Ty n} -> Env g g' d -> CoEnv g d d' -> CoTerm g' a d' -> CoTerm g a d 
  substCoTerm subt subc (CoVar _ x)  = subCoVar subc x 
  substCoTerm subt subc Empty      = Empty 
  substCoTerm subt subc (Mut s x)    = Mut s $ subst (keepS subt) (wkRC subc) x   
  substCoTerm subt subc (MatP a b x)   = MatP a b $ subst (keepS (keepS subt)) (wkRC (wkRC subc)) x
  substCoTerm subt subc (MatS a b x y) = MatS a b (subst (keepS subt) (wkRC subc) x) (subst (keepS subt) (wkRC subc) y) 
  substCoTerm subt subc (AppC x y) = AppC (substValue subt subc x) (substCoTerm subt subc y) 
  substCoTerm subt subc (Out c) = Out $ subst (keepS subt) (wkRC subc) c 

public export
subst1 : {g, d : Ctx} -> {n : Nat} -> {a : Ty n} -> Cmd (E a::g) d -> Value g a d -> Cmd g d
subst1 c v = subst (ConsV idSub v) idCoSub c 

subst2 : {g, d : Ctx} -> {n : Nat} ->  {a, b : Ty n} -> Cmd (E a :: E b::g) d 
    -> Value g a d -> Value g b d -> Cmd g d
subst2 c v1 v2 = subst (ConsV (ConsV idSub v2) v1) idCoSub c 

public export
cosubst1 : {g, d : Ctx} -> {n : Nat} ->  {a : Ty n} -> Cmd g (E a::d) -> CoTerm g a d -> Cmd g d
cosubst1 c co = subst idSub (ConsC idCoSub co) c

public export
subCmd : {g, d : Ctx} -> {n : Nat} ->  {b : Ty n} 
    -> Cmd g (E b :: d) -> Cmd (E b :: g) d -> Cmd g d
subCmd out body = subst idSub (ConsC idCoSub (Mut "" body)) out

public export
reduce : {g, d : Ctx} -> Cmd g d -> Run (Cmd g d)
reduce (Let _ l r) = Ok $ subCmd l r 
reduce (C (Mu _  c)       e )          = Ok $ cosubst1 c e
reduce (C (Val  v) (Mut _ c))          = Ok $ subst1 c v
reduce (C (Val (FixV s c)) co)           =  let v = FixV s c in
  Ok $ (subst1 (cosubst1 c (wkCL co)) v) 
reduce (C (Val (Pair t u)) (MatP _ _ c))   = Ok $ subst1 (subst1 c (wkL t)) u 
reduce (C (Val (Inl v)) (MatS _ _ l _))    = Ok $ subst1 l v 
reduce (C (Val (Inr v)) (MatS _ _ _ r))    = Ok $ subst1 r v
reduce (C (Val (Lam _ _ c)) (AppC t e))    = Ok $ cosubst1 (subst1 c (wkVR t)) e
reduce (C (Val (In v)) (Out c)) = Ok $ subst1 c v 
reduce _ = Stop 

public export
stepIter : {g, d : Ctx} -> Cmd g d -> Cmd g d
stepIter = iter reduce