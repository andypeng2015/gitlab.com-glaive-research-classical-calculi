module IsoRecursive.CBV.Term

import IsoRecursive.CBV.Ty
import IsoRecursive.CBV.Ctx
import Data.Fin 
import Ctxs.Run 
import Data.List.Elem 
import Ctxs.Thin 
import Ctxs.SubList

-- TODO: remove!
%default partial 

-- Iso-recursive types for System L
-- E is an existential wrapper to hide the scope of the type
mutual 
  public export
  data Cmd : Ctx -> Ctx -> Type where 
    C : {a : Ty n} -> Term g a d -> CoTerm g a d -> Cmd g d
    Let : {n : Nat} -> {a : Ty n} -> Cmd g (E a::d) -> Cmd (E a::g) d -> Cmd g d
--    C : {a : Ty n} -> {auto prf : IsSubList dl d} -> {auto prf1 : IsSubList gr g} 
--      ->  Term g a dl -> CoTerm gr a d -> Cmd g d

  public export
  data Term : Ctx -> Ty n -> Ctx -> Type where
    Val  : Value g a d -> Term g a d
    Mu   : {n : Nat} -> {a : Ty n} -> Cmd g (E a::d) -> Term g a d

  public export
  data Value : Ctx -> Ty n -> Ctx -> Type where
    Var  : Elem (E a) g -> Value g a d
    Pair : Value g a d -> Value g b d -> Value g (Ten a b) d
    Inl : {x, y : Ty n} -> Value g x d -> Value g (Sum x y) d
    Inr : {x, y : Ty n} -> Value g y d -> Value g (Sum x y) d
    Lam  : {n : Nat} -> {a, b : Ty n} -> Cmd (E a::g) (E b::d) -> Value g (Imp a b) d
    FixV : {n : Nat} -> {a : Ty n} -> Cmd (E a::g) (E a::d) -> Value g a d
    Triv : Value g One d 
    In   : {f : Ty (S n)} -> Value g (subst1t f (Fix f)) d  -> Value g (Fix f) d

  public export
  data CoTerm : Ctx -> Ty n -> Ctx -> Type where
    CoVar : Elem (E a) d -> CoTerm g a d
    Empty : CoTerm g a d
    Mut   : {n : Nat} -> {a : Ty n} -> Cmd (E a::g) d -> CoTerm g a d
    MatP  : {n : Nat} -> {x, y : Ty n} -> Cmd (E x :: E y::g) d -> CoTerm g (Ten x y) d
    MatS  : {n : Nat} -> {x, y : Ty n} -> Cmd (E x::g) d -> Cmd (E y::g) d -> CoTerm g (Sum x y) d 
    AppC  : Value g a d -> CoTerm g b d -> CoTerm g (Imp a b) d
    Out   : CoTerm g (subst1t f (Fix f)) d -> CoTerm g (Fix f) d
    Out' : Cmd (E (subst1t f b) :: g) d -> CoTerm g (Fix f) d 

--  Out   : {f : Ty (S n)} -> Cmd (E (subst1t f (Fix f)) :: g) d -> CoTerm g (Fix f) d            
--  Out   : {f : Ty (S n)} -> Cmd (E f :: g) d -> CoTerm g (Fix f) d            

NAT : Ty 0
NAT = Fix (Sum One (TVar FZ))

exCmd : Cmd [E NAT] [] 
--exCmd = C (Val $ Var Here) (Out $ Mut ?xls)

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
  rename tht thc (Let t c) = 
    Let (rename tht (Keep thc) t) (rename (Keep tht) thc c)

  export
  renameTerm : Thin g g' -> Thin d d' -> Term g' a d' -> Term g a d 
  renameTerm tht thc (Val v) = Val $ renameValue tht thc v
  renameTerm tht thc (Mu c) = Mu $ rename tht (Keep thc) c

  export
  renameValue : Thin g g' -> Thin d d' -> Value g' a d' -> Value g a d 
  renameValue tht thc (Var x)    = Var $ renVar tht x  
  renameValue tht thc (Pair x y) = Pair (renameValue tht thc x) (renameValue tht thc y) 
  renameValue tht thc (Inl x)    = Inl $ renameValue tht thc x
  renameValue tht thc (Inr x)    = Inr $ renameValue tht thc x 
  renameValue tht thc (Lam x)    = Lam $ rename (Keep tht) (Keep thc) x
  renameValue _ _ Triv = Triv
  renameValue tht thc (FixV c) =  FixV $ rename (Keep tht) (Keep thc) c
  renameValue tht thc (In v) = In $ renameValue tht thc v 

  renameCoTerm : Thin g g' -> Thin d d' -> CoTerm g' a d' -> CoTerm g a d 
  renameCoTerm tht thc (CoVar x)  = CoVar $ renVar thc x  
  renameCoTerm tht thc Empty      = Empty 
  renameCoTerm tht thc (Mut x)    = Mut $ rename (Keep tht) thc x  
  renameCoTerm tht thc (MatP x)   = MatP $ rename (Keep (Keep tht)) thc x 
  renameCoTerm tht thc (MatS x y) = MatS (rename (Keep tht) thc x) (rename (Keep tht) thc y) 
  renameCoTerm tht thc (AppC x y) = AppC (renameValue tht thc x) (renameCoTerm tht thc y)
  renameCoTerm tht thc (Out c) = ?fixme2 -- Out $ rename (Keep tht) thc c

leftAct : {d : Ctx} -> Env g g' d -> Thin sig g -> Env sig g' d 
leftAct NilV env = NilV
leftAct (ConsV sig t) th = ConsV (leftAct sig th) (renameValue th ids t)

rightAct : {g : Ctx} -> CoEnv g d d' -> Thin sig d -> CoEnv g sig d' 
rightAct NilC env = NilC
rightAct (ConsC sig t) th = ConsC (rightAct sig th) (renameCoTerm ids th t)

dropS : {g, d : Ctx} -> Env g g' d -> Env (a :: g) g' d 
dropS sub = leftAct sub DropT 

keepS : {g, d : Ctx} -> Env g g' d -> Env (E a :: g) (E a :: g') d 
keepS sub = ConsV (dropS sub) (Var Here)

dropC : {g, d : Ctx} -> CoEnv g d d' -> CoEnv g (a :: d) d' 
dropC sub = rightAct sub DropT 

keepC : {g, d : Ctx} -> CoEnv g d d' -> CoEnv g (E a :: d) (E a :: d')
keepC env = ConsC (dropC env) (CoVar Here)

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
idSub {g = (E x :: xs)} = keepS $ idSub {g = xs} 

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
  subst subt subc (Let c1 c2) = 
    Let (subst (wkR subt) (keepC subc) c1) (subst (keepS subt) (wkRC subc) c2)

  substTerm : {g, d, d', g' : Ctx} ->  Env g g' d -> CoEnv g d d' -> Term g' a d' -> Term g a d 
  substTerm subt subc (Val x) = Val $ substValue subt subc x  
  substTerm subt subc (Mu x) 
    = Mu $ subst (wkR subt) (keepC subc) x 

  substValue : {g, d, d', g' : Ctx}  -> Env g g' d -> CoEnv g d d' -> Value g' a d' -> Value g a d
  substValue subt subc (Var x)    = subVar subt x 
  substValue subt subc (Pair x y) = Pair (substValue subt subc x) (substValue subt subc y) 
  substValue subt subc (Inl x)    = Inl (substValue subt subc x)
  substValue subt subc (Inr x)    = Inr (substValue subt subc x) 
  substValue subt subc (Lam x)    = Lam $ subst (wkR (keepS subt)) (wkRC (keepC subc)) x
  substValue _ _ Triv = Triv
  substValue subt subc (FixV c) = FixV $ subst (wkR (keepS subt)) (wkRC (keepC subc)) c
  substValue subt subc (In v) = In $ substValue  subt subc v

  substCoTerm : {g, d, d', g' : Ctx} ->  Env g g' d -> CoEnv g d d' -> CoTerm g' a d' -> CoTerm g a d 
  substCoTerm subt subc (CoVar x)  = subCoVar subc x 
  substCoTerm subt subc Empty      = Empty 
  substCoTerm subt subc (Mut x)    = Mut $ subst (keepS subt) (wkRC subc) x   
  substCoTerm subt subc (MatP x)   = MatP $ subst (keepS (keepS subt)) (wkRC (wkRC subc)) x
  substCoTerm subt subc (MatS x y) = MatS (subst (keepS subt) (wkRC subc) x) (subst (keepS subt) (wkRC subc) y) 
  substCoTerm subt subc (AppC x y) = AppC (substValue subt subc x) (substCoTerm subt subc y) 
  substCoTerm subt subc (Out c) = ?fixme -- Out $ subst (keepS subt) (wkRC subc) c 

public export
subst1 : {g, d : Ctx} -> {n : Nat} -> {a : Ty n} -> Cmd (E a::g) d -> Value g a d -> Cmd g d
subst1 c v = subst (ConsV idSub v) idCoSub c 

subst2 : {g, d : Ctx} -> {n : Nat} -> {a, b : Ty n} -> Cmd (E a :: E b::g) d 
    -> Value g a d -> Value g b d -> Cmd g d
subst2 c v1 v2 = subst (ConsV (ConsV idSub v2) v1) idCoSub c 

public export
cosubst1 : {g, d : Ctx} -> {n : Nat} ->  {a : Ty n} -> Cmd g (E a::d) -> CoTerm g a d -> Cmd g d
cosubst1 c co = subst idSub (ConsC idCoSub co) c

public export
subCmd : {g, d : Ctx} -> {n : Nat} -> {b : Ty n} 
    -> Cmd g (E b :: d) -> Cmd (E b :: g) d -> Cmd g d
subCmd out body = subst idSub (ConsC idCoSub (Mut body)) out

public export
reduce : {g, d : Ctx} -> Cmd g d -> Run (Cmd g d)
reduce (Let l r) = Ok $ subCmd l r 
reduce (C (Mu c)       e )           = Ok $ cosubst1 c e
reduce (C (Val  v) (Mut c))          = Ok $ subst1 c v
reduce (C (Val (FixV c)) co)         =  let v = FixV c in
  Ok $ (subst1 (cosubst1 c (wkCL co)) v) 
reduce (C (Val (Pair t u)) (MatP c))   = Ok $ subst1 (subst1 c (wkL t)) u 
reduce (C (Val (Inl v)) (MatS l _))    = Ok $ subst1 l v 
reduce (C (Val (Inr v)) (MatS _ r))    = Ok $ subst1 r v
reduce (C (Val (Lam  c)) (AppC t e))    = Ok $ cosubst1 (subst1 c (wkVR t)) e
reduce (C (Val (In v)) (Out c)) = Ok $ ?subst1'' c v 
reduce _ = Stop 

public export
stepIter : {g, d : Ctx} -> Cmd g d -> Cmd g d
stepIter = iter reduce