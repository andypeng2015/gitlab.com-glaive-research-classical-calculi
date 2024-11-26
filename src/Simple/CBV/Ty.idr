module Simple.CBV.Ty 

import Data.Fin 
import Ctxs.ThinFin
import Decidable.Equality

public export
data Ty : Nat -> Type where
  One  : Ty n
  TVar : Fin n -> Ty n
  Imp  : Ty n -> Ty n -> Ty n
  Ten : Ty n -> Ty n -> Ty n
  Sum  : Ty n -> Ty n -> Ty n
  Fix   : Ty (S n) -> Ty n
  LIST : Ty n 
  NAT : Ty n 

data TyEq : Ty n -> Ty n -> Type where
  One' : TyEq One One
  Imp' : TyEq (Imp a b) (Imp c d)
  Sum' : TyEq (Sum a b) (Sum c d)
  Ten' : TyEq (Ten a b) (Ten c d)
  

view : (a, b : Ty n) -> Maybe (TyEq a b)
view One One = Just One'
view (TVar x) b = ?view_rhs_1
view (Imp x y) (Imp x' y') = Just Imp' 
view (Sum x y) (Sum x' y') = Just Sum' 
view (Ten x y) (Ten x' y') = Just Ten' 
view (Fix x) b = ?view_rhs_5
view LIST b = ?view_rhs_6
view NAT b = ?view_rhs_7
view _ _ = Nothing 

viewDiag : (t : Ty n) -> Not (view t t = Nothing)
viewDiag One = absurd
viewDiag (TVar x) = ?xls_1 
viewDiag (Imp x y) = absurd 
viewDiag (Ten x y) = absurd 
viewDiag (Sum x y) = absurd 
viewDiag (Fix x) = ?xls_5 
viewDiag LIST = ?xls_6 
viewDiag NAT = ?xls_7 

Biinjective Imp where 
  biinjective Refl = (Refl, Refl) 

Biinjective Sum where 
  biinjective Refl = (Refl, Refl) 

Biinjective Ten where 
  biinjective Refl = (Refl, Refl) 

public export
DecEq (Ty n) where 
  decEq a b with (view a b)
    decEq a b | Nothing = ?ass_0 
    decEq One One | (Just One') = Yes Refl 
    decEq (Imp a b) (Imp c d) | (Just Imp') = decEqCong2 (decEq a c) (decEq b d) 
    decEq (Sum a b) (Sum c d) | (Just Sum') = decEqCong2 (decEq a c) (decEq b d) 
    decEq (Ten a b) (Ten c d) | (Just Ten') = decEqCong2 (decEq a c) (decEq b d) 
    decEq _ _ | _ = ?oops

data Env : Nat -> Nat -> Type where
  Nil   : Env n 0
  (::)  : Env n k -> Ty n -> Env n (S k)

public export
renameTy : Thin a b -> Ty b -> Ty a
renameTy rho One = One 
renameTy rho (TVar y) = TVar $ renVar rho y
renameTy rho (Imp y z) = Imp (renameTy rho y) (renameTy rho z)
renameTy rho (Ten y z) = Ten (renameTy rho y) (renameTy rho z)
renameTy rho (Sum y z) = Sum (renameTy rho y) (renameTy rho z)
renameTy rho (Fix y) = Fix $ renameTy (Keep rho) y
renameTy rho LIST = LIST
renameTy rho NAT = NAT

subTyVar : Env g d -> Fin d -> Ty g 
subTyVar (s :: t) FZ = t
subTyVar (s :: t) (FS y) = subTyVar s y 

thinCompSub : Env d s -> Thin g d -> Env g s 
thinCompSub [] b = []
thinCompSub (s :: t) b = thinCompSub s b :: renameTy b t

dropS : {g : _} -> Env g d -> Env (S g) d 
dropS s = thinCompSub s wk

keepS : {g : _} -> Env g d -> Env (S g) (S d)
keepS s = dropS s :: TVar FZ

subTy : {g : _} -> Env g d -> Ty d -> Ty g
subTy s One = One 
subTy s (TVar y) = subTyVar s y
subTy s (Imp y z) = Imp (subTy s y) (subTy s z)
subTy s (Ten y z) = Ten (subTy s y) (subTy s z)
subTy s (Sum y z) = Sum (subTy s y) (subTy s z)
subTy s (Fix y) = Fix $ subTy (keepS s) y
subTy s LIST = LIST
subTy s NAT = NAT

idSub : {g : _} -> Env g g 
idSub {g = 0} = Nil
idSub {g = (S k)} = idSub

public export
subst1t : {n : _} -> Ty (S n) -> Ty n -> Ty n
subst1t body val = subTy (idSub :: val) body 
