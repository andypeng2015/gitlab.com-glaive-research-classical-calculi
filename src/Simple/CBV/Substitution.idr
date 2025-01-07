module Simple.CBV.Substitution 

import Simple.CBV.Ty 
import Simple.CBV.Term 
import Simple.CBV.Renaming
import Ctxs.Thin 

import Data.List.Elem 
import Data.List.Quantifiers

public export
data Env : Ctx -> Ctx -> Ctx -> Type where 
  NilV  : Env g [] d 
  ConsV : Value g a d -> Env g g' d -> Env g (a::g') d 

public export
data CoEnv : Ctx -> Ctx -> Ctx -> Type where 
  NilC  : CoEnv g Nil d 
  ConsC : CoTerm g a d -> CoEnv g d' d -> CoEnv g (a :: d') d 

public export
leftAct : {d : Ctx} -> Env g g' d -> Thin sig g -> Env sig g' d 
leftAct NilV env = NilV
leftAct (ConsV t sig) th = ConsV (renameValue th ids t) (leftAct sig th) 

public export
rightAct : {g : Ctx} -> CoEnv g d d' -> Op Thin d' sig -> CoEnv g d sig 
rightAct NilC env = NilC
rightAct (ConsC t sig) th = ConsC (renameCoTerm ids th t) (rightAct sig th) 

public export
dropS : {g, d : Ctx} -> Env g g' d -> Env (a :: g) g' d 
dropS sub = leftAct sub DropT 

public export
keepS : {g, d : Ctx} -> Env g g' d -> Env (a :: g) (a :: g') d 
keepS sub = ConsV (Var Here) (dropS sub) 

public export
dropC : {g, d' : Ctx} -> CoEnv g d d' -> CoEnv g d (a::d') 
dropC sub = rightAct sub DropT 

public export
keepC : {g, d' : Ctx} -> CoEnv g d d' -> CoEnv g (a :: d) (a :: d')
keepC env = ConsC (CoVar Here) (dropC env) 

public export
wkL : {g, d : Ctx} -> Value g x d -> Value (y :: g) x d
wkL v = renameValue DropT ids v 

public export
wkVR : {g, d : Ctx} -> Value g x d -> Value g x (a::d)
wkVR v = renameValue ids DropT v 

public export
wkR : {g, d : Ctx} -> Env g g' d -> Env g g' (v :: d)
wkR NilV = NilV
wkR (ConsV v env) = ConsV (renameValue ids DropT v) (wkR env) 

public export
wkRC : {g, d' : Ctx} -> CoEnv g d d' -> CoEnv (v::g) d d'
wkRC NilC = NilC
wkRC (ConsC v env) = ConsC (renameCoTerm DropT ids v) (wkRC env) 

public export
idSub : {g, d : Ctx} -> Env g g d 
idSub {g = []} = NilV 
idSub {g = (x :: xs)} = keepS $ idSub {g = xs} 

public export
idCoSub : {g, d : Ctx} -> CoEnv g d d 
idCoSub {d = []} = NilC 
idCoSub {d = (x :: xs)} = keepC $ idCoSub {d = xs} 

public export
subVar : Env g g' d -> Elem a g' -> Value g a d
subVar (ConsV x y) Here = x
subVar (ConsV y z) (There x) = subVar z x  

public export
subCoVar : CoEnv g d d' -> Elem a d -> CoTerm g a d'
subCoVar (ConsC x y) Here = x 
subCoVar (ConsC y z) (There x) = subCoVar z x 

mapAll : ({0 a : _} -> p a -> p' a) -> All p as -> All p' as
mapAll f [] = []
mapAll f (x :: y) = f x :: mapAll f y

mutual
  public export
  subst : {g, d, d', g' : Ctx} -> Env g' g d' -> CoEnv g' d d' -> Cmd g d -> Cmd g' d'
  subst subt subc (C t c) = C (substTerm subt subc t) (substCoTerm subt subc c) 
  subst subt subc (Let c1 c2) = 
    Let (substValue subt subc c1) (subst (keepS subt) (wkRC subc) c2)
  subst subt subc (LetRec v c) = 
    LetRec (substValue (?xs subt) (?l subc) v) (subst ?x ?o c)

  public export
  substTerm : {g, d, d', g' : Ctx} -> Env g' g d' -> CoEnv g' d d' -> Term g a d -> Term g' a d' 
  substTerm subt subc (Val x) = Val $ substValue subt subc x  
  substTerm subt subc (Mu x) 
    = Mu $ subst (wkR subt) (keepC subc) x 

  public export
  substValue : {g, d, d', g' : Ctx} -> Env g' g d' -> CoEnv g' d d' -> Value g a d  -> Value g' a d'
  substValue subt subc (Var x)    = subVar subt x 
  substValue subt subc (Pairs ps) = Pairs (mapAll (substValue subt subc) ps)  
  substValue subt subc (Inj e x)  = Inj e  (substValue subt subc x)
  substValue subt subc (InjV e x) = InjV e (substValue subt subc x)
  substValue subt subc (Lam x)    = Lam $ subst (wkR (keepS subt)) (wkRC (keepC subc)) x
  substValue _ _ Zero = Zero
  substValue subt subc (Succ t) = Succ $ substValue subt subc t 
  substValue _ _ Nil = Nil
  substValue subt subc (Cons a m) = Cons (substValue subt subc a) (substValue subt subc m)
  substValue subt subc (FixV c) = ?bs --FixV $ substValue (keepS subt) (wkRC subc) c
  substValue subt subc (FixV' c) = ?bsx --FixV $ substValue (keepS subt) (wkRC subc) c

  public export
  substCoTerm : {g, d, d', g' : Ctx} -> Env g' g d' -> CoEnv g' d d' -> CoTerm g a d -> CoTerm g' a d' 
  substCoTerm subt subc (CoVar x)  = subCoVar subc x 
  substCoTerm subt subc Empty      = Empty 
  substCoTerm subt subc (Mut x)    = Mut $ subst (keepS subt) (wkRC subc) x   
--  substCoTerm subt subc (MatP x)   = MatP $ subst (keepS (keepS subt)) (wkRC (wkRC subc)) x
--  substCoTerm subt subc (MatS x y) = MatS (subst (keepS subt) (wkRC subc) x) (subst (keepS subt) (wkRC subc) y) 
  substCoTerm subt subc (AppC x y) = AppC (substValue subt subc x) (substCoTerm subt subc y) 
  substCoTerm subt subc (CaseList a m) = CaseList (subst subt subc a) (subst (keepS (keepS subt)) (wkRC (wkRC subc)) m) 
  substCoTerm subt subc (MatchNPair ps) = MatchNPair  (subst (?xxx subt) (?z subc) ps)
  substCoTerm subt subc (MatchCase cs) = MatchCase $ ?mapAlls (subst (keepS subt) (wkRC subc)) cs
  substCoTerm subt subc (MatchVar cs) = MatchVar $ ?maps (subst (keepS subt) (wkRC subc)) cs

public export
subst1 : {g, d : Ctx} -> {a : Ty} -> Cmd (a::g) d -> Value g a d -> Cmd g d
subst1 c v = subst (ConsV v idSub) idCoSub c 

public export
subst2 : {g, d : Ctx} -> {a, b : Ty} -> Cmd (a::b::g) d 
    -> Value g a d -> Value g b d -> Cmd g d
subst2 c v1 v2 = subst (ConsV v1 (ConsV v2 idSub )) idCoSub c 

public export
cosubst1 : {g, d : Ctx} -> {a : Ty} -> Cmd g (a::d) -> CoTerm g a d -> Cmd g d
cosubst1 c co = subst idSub (ConsC co idCoSub) c

public export
biSubst :  {g, d : Ctx} -> {a, b : Ty} -> Cmd (a::g) (b::d) -> Value g a d -> CoTerm g b d -> Cmd g d

public export
subCmd : {g, d : Ctx} -> {b : Ty} 
    -> Cmd g (b :: d) -> Cmd (b :: g) d -> Cmd g d
subCmd c1 c2 = subst idSub (ConsC (Mut c2) idCoSub) c1