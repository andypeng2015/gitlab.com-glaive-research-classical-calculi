module Polymorphic.CBV.Scoped.Ty 

import Data.Fin 
import Ctxs.ThinFin 

export infixr 5 ~> 

%default total 

public export
-- The output context is trivial
-- This should really be linear to emphasize that
data Ty : Nat -> Nat -> Type where 
  TVar   : Fin n -> Ty n m
  TCoVar : Fin m -> Ty n m 
  Zero : Ty n m
  One  : Ty n m
  (~>) : Ty a m -> Ty a m -> Ty a m
  (+)  : Ty a m -> Ty a m -> Ty a m
  Ten  : Ty a m -> Ty a m -> Ty a m

  Fix    : Ty (S n) m -> Ty n m
  Exists : Ty (S n) m -> Ty n m
  Forall : Ty (S n) m -> Ty n m

public export
data Env : Nat -> Nat -> Nat -> Type where
  Nil    : Env g Z d
  ConsV  : Ty g d -> Env g i d -> Env g (S i) d

public export
data CoEnv : Nat -> Nat -> Nat -> Type where
  NilC    : CoEnv g Z d
  ConsC   : Ty g d -> CoEnv g i d -> CoEnv g (S i) d

ex : Ty 1 0 
ex = Ten (TVar FZ) (TVar FZ)

public export
-- We're not really doing anything with the second thinning
renTy : Thin a' a -> Op Thin b b' -> Ty a b -> Ty a' b'
renTy tl tr (TVar x) = TVar $ renVar tl x 
renTy tl tr Zero     = Zero 
renTy tl tr One      = One 
renTy tl tr (x ~> y)  = (renTy tl tr x) ~> (renTy tl tr y) 
renTy tl tr (x + y)   = (renTy tl tr x) + (renTy tl tr y) 
renTy tl tr (Ten x y) = (renTy tl tr x) `Ten` (renTy tl tr y) 
renTy tl tr (Fix x)   = Fix $ renTy (Keep tl) tr x 
renTy tl tr (Exists x) = Fix $ renTy (Keep tl) tr x 
renTy tl tr (Forall x) = Fix $ renTy (Keep tl) tr x 
renTy tl tr (TCoVar t) = TCoVar $ renVar tr t

--public export
--BiEnv : Nat -> Nat -> Nat -> Nat -> Type 
--BiEnv g' g d d' = (Env g' g d', CoEnv g' d d') 
public export
actVar : Env g' g d' -> Fin g -> Ty g' d'
actVar (ConsV x y) FZ = x
actVar (ConsV x z) (FS y) = actVar z y

public export
rightAct : {r : Nat} -> Env d s r -> Thin g d -> Env g s r 
rightAct [] b = []
rightAct (ConsV s t) b = ConsV (renTy b idThin s) (rightAct t b) 

public export
rightActOp : {g : Nat} -> CoEnv g d d' -> Op Thin d' sig -> CoEnv g d sig 
rightActOp NilC env = NilC
rightActOp (ConsC sig t) th = ConsC (renTy idThin th sig) (rightActOp t th) 

public export
dropS : {g : _} -> {r : Nat} -> Env g d r -> Env (S g) d r
dropS s = rightAct s wk

public export
exl : {n, d : Nat} -> Env n m d -> Env (S n) (S m) d 
exl env = ConsV (TVar FZ) (dropS env)

public export
dropC : {g, ys : Nat} -> CoEnv g xs ys -> CoEnv g xs (S ys)
dropC s = rightActOp s wk

public export
keepC : {g, ys : Nat} -> CoEnv g xs ys -> CoEnv g (S xs) (S ys)
keepC co = ConsC (TCoVar FZ) (dropC co) 

public export
idSub : {g, d : Nat} -> Env g g d
idSub {g = 0} = Nil 
idSub {g = (S xs)} = exl $ idSub {g = xs} 

public export
idCoSub : {g, d : Nat} -> CoEnv g d d 
idCoSub {d = 0} = NilC 
idCoSub {d = (S xs)} = keepC $ idCoSub {d = xs} 


public export
renId : (x : Ty n m) -> renTy ThinFin.idThin ThinFin.idThin x = x
renId (TVar x)   = ?wh_0 
renId (TCoVar x) = ?wh_1 
renId Zero = Refl 
renId One  = Refl 
renId (x ~> y)  = ?wh_4 
renId (x + y)   = ?wh_5 
renId (Ten x y) = ?wh_6 
renId (Fix x)   =  ?wh_7 
renId (Exists x) = ?wh_8 
renId (Forall x) = ?wh_9 

public export
idEq : (s : Env g g' d) -> rightAct s ThinFin.idThin = s  
idEq [] = Refl 
idEq (ConsV x y) = cong2 (ConsV) (renId x) (idEq y)

public export
idEqOp : (s : CoEnv g d d') -> rightActOp s ThinFin.idThin = s  
idEqOp s = ?what 

public export
data IsSubNat : Nat -> Nat -> Type where
  Id    :                      IsSubNat           l     l
  ConsR : IsSubNat     l  m -> IsSubNat           l  (S m)

public export
data BiEnv : Nat -> Nat -> Nat -> Nat -> Type where 
  InEnv : {dr, gl : Nat} 
    -> {auto subb : IsSubNat gl g'} 
    -> {auto subd : IsSubNat dr d'} 
    -> Env g' g dr -> CoEnv gl d d' -> BiEnv g' g d d'  

public export
idBiSub :  {a, b : Nat} -> BiEnv a a b b
idBiSub = InEnv {subb=Id, subd=Id} idSub idCoSub 

public export
extl : {g', d' : Nat} -> BiEnv g' g d d' -> BiEnv (S g') (S g) d d'
extl (InEnv g d)  = InEnv (exl g) d  

public export
subToTh : {dr : Nat} -> IsSubNat dr d' -> Thin d' dr
subToTh Id = idThin
subToTh (ConsR x) = Drop $ subToTh x

public export
outVars : {g' : Nat} -> BiEnv g' g d d' -> Fin g -> Ty g' d' 
outVars (InEnv {subd} (ConsV v env) y) FZ = renTy idThin (subToTh subd) v   
outVars (InEnv {subd} (ConsV v env) y) (FS x) = outVars (InEnv env y) x 

public export
outCoVars : {d' : Nat} -> BiEnv g' g d d' -> Fin d -> Ty g' d'
outCoVars (InEnv {subb} v (ConsC c env)) FZ     = renTy (subToTh subb) idThin c 
outCoVars (InEnv {subb} y (ConsC c env)) (FS x) = outCoVars (InEnv y env) x  

public export
substTy : {g', d' : Nat} -> BiEnv g' g d d' -> Ty g d -> Ty g' d' 
substTy sub (TVar x)   = outVars sub x 
substTy sub (TCoVar x) = outCoVars sub x
substTy env Zero      = Zero 
substTy env One       = One 
substTy env (x ~> y)  = (substTy env x) ~> (substTy env y) 
substTy env (x + y)   = (substTy env x) + (substTy env y)  
substTy env (Ten x y) = (substTy env x) `Ten` (substTy env y)  
substTy env (Fix x)   = Fix $ substTy (extl env) x  
substTy env (Exists x) = Exists $ substTy (extl env) x  
substTy env (Forall x) = Forall $ substTy (extl env) x  
