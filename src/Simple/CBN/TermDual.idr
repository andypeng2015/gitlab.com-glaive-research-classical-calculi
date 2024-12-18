module Simple.CBN.TermDual

import Simple.CBN.Ty

import Data.List.Elem 
import Ctxs.Thin
import Ctxs.Run 

-- Version of Term that flips the contexts
mutual 
  public export
  data Cmd : Ctx -> Ctx -> Type where 
    C : {a : Ty} -> CoTerm g a d -> Term g a d -> Cmd g d

  public export
  data Term : Ctx -> Ty -> Ctx -> Type where
    CoVarN : Elem a g                    -> Term d a g
    
    Mu   : Cmd (a::d) g                  -> Term d a g

    MatR : Cmd (a::d) g  -> Cmd (b::d) g -> Term d (With a b) g
    MatPar : Cmd (a::b::d) g             -> Term d (Par a b) g

  public export
  data CoTerm : Ctx -> Ty -> Ctx -> Type where
    Mut   : Cmd d (a::g)                 -> CoTerm d a g
    CoVal : Stack d a g                  -> CoTerm d a g

  public export
  data Stack : Ctx -> Ty -> Ctx -> Type where
    VarN   : Elem a d                   -> Stack d a g

    Empty  : Stack d a g
    Fst    : Stack g a d                -> Stack g (With a b) d 
    Snd    : Stack g b d                -> Stack g (With a b) d 
    Para   : Stack g a d -> Stack g b d -> Stack g (Par a b) d

-- Ok, this is flipped, as expected
fst : {a, b : Ty} -> Cmd [a] [With a b] 
fst = C (CoVal $ Fst $ VarN Here) (CoVarN Here) 

public export
data Env : Ctx -> Ctx -> Ctx -> Type where 
  NilV  : Env g [] d 
  ConsT : Term g a d -> Env g g' d -> Env g (a::g') d 

public export
data CoEnv : Ctx -> Ctx -> Ctx -> Type where 
  NilS  : CoEnv g [] d
  ConsS : Stack g a d -> CoEnv g d' d -> CoEnv g (a :: d') d

mutual
  export
  rename : Thin d' d -> Op Thin g g' -> Cmd d g -> Cmd d' g'  
  rename thc tht (C c t) 
    = C (renameCoTerm thc tht c) (renameTerm thc tht t) 

  export
  renameCoTerm : Thin d' d -> Op Thin g g' -> CoTerm d a g -> CoTerm d' a g'
  renameCoTerm thc tht (CoVal v) = CoVal $ renameStack thc tht v
  renameCoTerm thc tht (Mut c) = Mut $ rename thc (Keep tht) c 

  export
  renameStack : Thin d' d -> Op Thin g g' -> Stack d a g -> Stack d' a g'
  renameStack thc tht (VarN x)  = VarN $ renVar thc x  
  renameStack thc tht (Para x y) = Para (renameStack thc tht x) (renameStack thc tht y) 
  renameStack thc tht (Fst x)    = Fst $ renameStack thc tht x
  renameStack thc tht (Snd x)    = Snd $ renameStack thc tht x 
  renameStack thc tht Empty      = Empty 

  renameTerm : Thin d' d -> Op Thin g g' -> Term d a g -> Term d' a g' 
  renameTerm thc tht (CoVarN x)    = CoVarN $ renVar tht x  
  renameTerm thc tht (Mu x)     = Mu $ rename (Keep thc) tht  x  
  renameTerm thc tht (MatPar x) = MatPar $ rename (Keep (Keep thc)) tht  x 
  renameTerm thc tht (MatR x y) = MatR (rename (Keep thc) tht  x) (rename (Keep thc) tht  y) 

{-
leftAct : {d : Ctx} -> Env g g' d -> Thin sig g -> Env sig g' d 
leftAct NilV env = NilV
leftAct (ConsT sig t) th = ConsT (leftAct sig th) (renameTerm th ids t)

rightAct : {g : Ctx} -> CoEnv g d d' -> Thin sig d -> CoEnv g sig d' 
rightAct NilS env = NilS
rightAct (ConsS sig t) th = ConsS (rightAct sig th) (renameStack ids th t)

dropS : {g, d : Ctx} -> Env g g' d -> Env (a :: g) g' d 
dropS sub = leftAct sub DropT 

keepS : {g, d : Ctx} -> Env g g' d -> Env (a :: g) (a :: g') d 
keepS sub = ConsT (dropS sub) (Var Here)

dropC : {g, d : Ctx} -> CoEnv g d d' -> CoEnv g (a :: d) d' 
dropC sub = rightAct sub DropT 

keepC : {g, d : Ctx} -> CoEnv g d d' -> CoEnv g (a :: d) (a :: d')
keepC env = ConsS (dropC env) (CoVar Here)

public export
wkSL : {g, d : Ctx} -> Stack g x d -> Stack (y :: g) x d
wkSL v = renameStack DropT ids v 

public export
wkSR : {g, d : Ctx} -> Stack g x d -> Stack g x (a::d)
wkSR v = renameStack ids DropT v 

public export
wkTL : {g, d : Ctx} -> Term g x d -> Term (y :: g) x d
wkTL v = renameTerm DropT ids v 

public export
wkTR : {g, d : Ctx} -> Term g x d -> Term g x (a::d)
wkTR v = renameTerm ids DropT v 

wkR : {g, d : Ctx} -> Env g g' d -> Env g g' (v :: d)
wkR NilV = NilV
wkR (ConsT env v) = ConsT (wkR env) (renameTerm ids DropT v)

wkRC : {g, d : Ctx} -> CoEnv g d d' -> CoEnv (v::g) d d'
wkRC NilS = NilS
wkRC (ConsS env v) = ConsS (wkRC env) (renameStack DropT ids v)

public export
idSub : {g, d : Ctx} -> Env g g d 
idSub {g = []} = NilV 
idSub {g = (x :: xs)} = keepS $ idSub {g = xs} 

public export
idCoSub : {g, d : Ctx} -> CoEnv g d d 
idCoSub {d = []} = NilS
idCoSub {d = (x :: xs)} = keepC $ idCoSub {d = xs} 

public export
subVar : Env g g' d -> Elem a g' -> Term g a d
subVar (ConsT x y) Here = y 
subVar (ConsT y z) (There x) = subVar y x  

public export
subCoVar : CoEnv g d d' -> Elem a d' -> Stack g a d
subCoVar (ConsS x y) Here = y 
subCoVar (ConsS y z) (There x) = subCoVar y x 

mutual
  subst : {g, d, d', g' : Ctx} -> Env g g' d -> CoEnv g d d' -> Cmd g' d' -> Cmd g d
  subst subt subc (C x y) = C (substTerm subt subc x) (substCoTerm subt subc y) 

  substTerm : {g, d, d', g' : Ctx} -> {a : Ty} -> Env g g' d -> CoEnv g d d' -> Term g' a d' -> Term g a d 
  substTerm subt subc (Var x)    = subVar subt x
  substTerm subt subc (Mu x)     = Mu $ subst (wkR subt) (keepC subc) x
  substTerm subt subc (Lam x)    = Lam $ subst (wkR (keepS subt)) (wkRC (keepC subc)) x 
  substTerm subt subc (MatR x y) = MatR (subst (wkR subt) (keepC subc) x) (subst (wkR subt) (keepC subc) y)
  substTerm subt subc (MatPar x) = MatPar (subst (wkR $ wkR subt) (keepC $ keepC subc) x)
  substTerm subt subc (CApp x y) = CApp (substTerm subt subc x) (substStack subt subc y)
  substTerm subt subc (CoCaseStr x y) = CoCaseStr (subst (wkR subt) (keepC subc) x) (subst (wkR subt) (keepC subc) y)
 
  substStack : {g, d, d', g' : Ctx} -> {a : Ty} -> Env g g' d -> CoEnv g d d' -> Stack g' a d'  -> Stack g a d
  substStack subt subc (CoVar x) = subCoVar subc x
  substStack subt subc Empty = Empty
  substStack subt subc (AppC x y) = AppC (substTerm subt subc x) (substStack subt subc y)
  substStack subt subc (Fst x) = Fst (substStack subt subc x)
  substStack subt subc (Snd x) = Snd (substStack subt subc x)
  substStack subt subc (Para x y) = Para (substStack subt subc x) (substStack subt subc y)
  substStack subt subc (SLam x) = SLam $ subst (wkR (keepS subt)) (wkRC (keepC subc)) x
  substStack subt subc (Hd x)   = Hd (substStack subt subc x)
  substStack subt subc (Tail x) = Tail (substStack subt subc x)

  substCoTerm : {g, d, d', g' : Ctx} -> {a : Ty} -> Env g g' d -> CoEnv g d d' -> CoTerm g' a d' -> CoTerm g a d 
  substCoTerm subt subc (Mut x) = Mut $ subst (keepS subt) (wkRC subc) x
  substCoTerm subt subc (CoVal x) = CoVal $ substStack subt subc x

subst1 : {g, d : Ctx} -> {a : Ty} -> Cmd (a :: g) d -> Term g a d -> Cmd g d
subst1 body t = subst (ConsT idSub t) idCoSub body

cosubst1 : {g, d : Ctx} -> {a : Ty} -> Cmd g (a :: d) -> Stack g a d -> Cmd g d
cosubst1 body s = subst idSub (ConsS idCoSub s) body 

cosubst2 : {g, d : Ctx} -> {a, b : Ty} -> Cmd g (a :: b :: d) -> Stack g a d -> Stack g b d -> Cmd g d
cosubst2 body s1 s2 = subst idSub (ConsS (ConsS idCoSub s2) s1) body 
 
reduce : {g, d : Ctx} -> Cmd g d -> Run (Cmd g d)
reduce (C t (Mut c))                       = Ok $ subst1 c t
reduce (C (Mu c) (CoVal cv))               = Ok $ cosubst1 c cv 
reduce (C (Lam c) (CoVal (AppC t e)))      = Ok $ cosubst1 (subst1 c (wkTR t)) e
reduce (C (MatR x _) (CoVal (Fst z)))      = Ok $ cosubst1 x z
reduce (C (MatR _ y) (CoVal (Snd z)))      = Ok $ cosubst1 y z
reduce (C (MatPar x) (CoVal (Para y z)))   = Ok $ cosubst2 x y z
reduce (C (CApp t e) (CoVal (SLam c)))     = Ok $ subst1 (cosubst1 c (wkSL e)) t
reduce (C (CoCaseStr c _) (CoVal (Hd x)))    = Ok $ cosubst1 c x 
reduce (C (CoCaseStr _ c') (CoVal (Tail x))) = Ok $ cosubst1 c' x
reduce _ = Stop
