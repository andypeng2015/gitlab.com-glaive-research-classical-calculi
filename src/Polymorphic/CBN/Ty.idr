module Polymorphic.CBN.Ty 
import Data.Fin  
import Ctxs.ThinNat

%default total 

export infixr 5 ~>
public export
data Ty : Nat -> Type where 
  TVar : Fin n -> Ty n
  Zero : Ty n 
  One : Ty n 
  (~>)   : Ty a -> Ty a -> Ty a
  (+)    : Ty a -> Ty a -> Ty a
  Ten : Ty n -> Ty n -> Ty n

  Fix : Ty (S n) -> Ty n
  Exists : Ty (S n) -> Ty n
  Forall : Ty (S n) -> Ty n

--  TLet   : Ty (S n) -> Ty n ->  Ty n 

public export
renameTy : Thin a b -> Ty b -> Ty a
renameTy rho (TVar y)     = TVar   $ renVar rho y
renameTy rho (Forall z)   = Forall $ renameTy (Keep rho) z
renameTy rho (Fix z)      = Fix $ renameTy (Keep rho) z
renameTy rho (y ~> z)     = renameTy rho y ~> renameTy rho z 
renameTy rho (y + z)      = renameTy rho y + renameTy rho z
renameTy rho (Ten x z)    = Ten (renameTy rho x) (renameTy rho z)
renameTy rho One          = One
renameTy rho Zero         = Zero
renameTy rho (Exists z)   = Exists $ renameTy (Keep rho) z

renId : (y : Ty n) -> renameTy idThin y = y

public export
wkTy : {n : _} -> Ty n -> Ty (S n)
wkTy t = renameTy wk t 

public export
data Env : Nat -> Nat -> Type where
  Nil    : Env g Z
  (::)   : Env g g' -> Ty g -> Env g (S g')

public export
subTyVar : Env g d -> Fin d -> Ty g 
subTyVar (s :: t) FZ = t
subTyVar (s :: t) (FS y) = subTyVar s y 

public export
rightAct : Env d s -> Thin g d -> Env g s 
rightAct [] b = []
rightAct (s :: t) b = rightAct s b :: renameTy b t

public export
idEq : (s : Env g d) -> rightAct s ThinNat.idThin = s  
idEq [] = Refl 
idEq (x :: y) = cong2 (::) (idEq x) (renId y) 

public export
eqDone : (e : Env 0 m) -> rightAct e Done = e 
eqDone [] = Refl
eqDone (x :: y) = ?proveThis (eqDone x)

public export
dropS : {g : Nat} -> Env g d -> Env (S g) d 
dropS s = rightAct s wk

public export
keepS : {g : Nat} -> Env g d -> Env (S g) (S d)
keepS s = dropS s :: TVar FZ


total public export
idSub : {g : Nat} -> Env g g 
idSub {g = 0} = Nil
idSub {g = (S g)} = keepS idSub 

public export
substTy : {n : _} -> Env n m -> Ty m -> Ty n 
substTy e (TVar x) = subTyVar e x 
substTy e Zero = Zero 
substTy e One = One 
substTy e (x ~> y)   = substTy e x ~> substTy e y 
substTy e (x + y)    = substTy e x + substTy e y 
substTy e (Ten x y)  = Ten (substTy e x) (substTy e y)  
substTy e (Fix x)    = Fix $ (substTy (keepS e) x) 
substTy e (Exists x) = Exists $ (substTy (keepS e) x) 
substTy e (Forall x) = Forall $ (substTy (keepS e) x) 

public export
subst1 : {n : _} -> Ty (S n) -> Ty n -> Ty n
subst1 inThis this = substTy (idSub :: this) inThis
