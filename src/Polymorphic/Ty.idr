module Polymorphic.Ty 

import Data.List.Elem 
import Ctxs.Thin 
import Decidable.Equality

export infixr 5 ~>
export infixr 5 ~~>

%default total 
public export
data Kind : Type where 
  Set : Kind
  (~~>) : Kind -> Kind -> Kind

public export
DecEq Kind where 
  decEq = ?what 


public export
Ctx : Type 
Ctx = List Kind 

mutual
  public export
  data Ty : List Kind -> Kind -> Type where 
    TVar : Elem a g -> Ty g a 
    Forall : {s : Kind} -> Ty (s :: g) k -> Ty g k 
    Exists : (s : Kind) -> Ty (s :: g) k -> Ty g k 
    Fix : Ty (Set :: g) Set -> Ty g Set 

    TFun : {s : Kind} -> Ty (s :: g) k -> Ty g (s ~~> k)
    TApp : Ty g (s ~~> k) -> Ty g s -> Ty g k

    One : Ty g Set 
    Ten : Ty g k -> Ty g k -> Ty g k 
    Sum : Ty g k -> Ty g k -> Ty g k
     
    (~>) : Ty g s -> Ty g s -> Ty g s 

-- A version with higher-kinds for functors
--    Forall' : Ty g (k ~~> Set) -> Ty g Set 
--    Exists' : Ty g (k ~~> Set) -> Ty g Set 

Prod : Ty g (Set ~~> (Set ~~> Set))
Prod = 
  TFun (TFun $ Forall $ 
    (TVar Here ~> (TVar (There Here) ~> TVar (There (There Here)))))

Prod' : Ty (Set::Set::g) Set
Prod' = Forall (TVar Here ~> (TVar (There Here) ~> TVar (There (There Here))))

public export
data Env : Ctx -> Ctx -> Type where 
  Nil  : Env g [] 
  (::) : Env g g' -> Ty g a -> Env g (a::g') 

public export
renameTy : Thin g d -> Ty d a -> Ty g a
renameTy r (TVar x) = TVar $ renVar r x
renameTy r (Forall x) = Forall $ renameTy (Keep r) x
renameTy r (Fix x) = Fix $ renameTy (Keep r) x
renameTy r (t ~> u) = (renameTy r t) ~> (renameTy r u)
renameTy r (Exists s t) = Exists s $ renameTy (Keep r) t
renameTy r (Ten t u) = Ten (renameTy r t) (renameTy r u)
renameTy r (Sum t u) = Sum (renameTy r t) (renameTy r u)
renameTy r (TFun t) = TFun $ renameTy (Keep r) t
renameTy r (TApp t u) = TApp (renameTy r t) (renameTy r u)
renameTy r One = One
--renameTy r (Forall' t) = Forall' $ renameTy r t
--renameTy r (Exists' t) = Exists' $ renameTy r t

public export
leftAct : Env g g' -> Thin sig g -> Env sig g' 
leftAct [] env = []
leftAct (sig :: t) th = (leftAct sig th) :: (renameTy th t)

public export
dropS : {g : Ctx} -> Env g g' -> Env (a :: g) g' 
dropS sub = leftAct sub DropT 

public export
keepS : {g : Ctx} -> Env g g' -> Env (a :: g) (a :: g') 
keepS sub = (dropS sub) :: (TVar Here)

public export
idSub : {g : Ctx} -> Env g g 
idSub {g = []} = []
idSub {g = (x :: xs)} = keepS $ idSub {g = xs} 

public export
subVar : Env g g' -> Elem a g' -> Ty g a
subVar (x :: y) Here = y 
subVar (y :: z) (There x) = subVar y x  

public export
substTy : {g : Ctx} -> Env g d -> Ty d a -> Ty g a
substTy s (TVar x) = subVar s x
substTy s (Forall t) = Forall $ substTy (keepS s) t
substTy s (Fix t) = Fix $ substTy (keepS s) t
substTy s (t ~> u) = (substTy s t) ~> (substTy s u)
substTy r (Exists s t) = Exists s $ substTy (keepS r) t
substTy r (Ten t u) = Ten (substTy r t) (substTy r u)
substTy r (Sum t u) = Sum (substTy r t) (substTy r u)
substTy r (TFun t) = TFun $ substTy (keepS r) t
substTy r (TApp t u) = TApp (substTy r t) (substTy r u)
substTy r One = One
--substTy r (Forall' t) = Forall' $ substTy r t
--substTy r (Exists' t) = Exists' $ substTy r t

public export
subst1t : {k : Kind} -> {g : Ctx} -> Ty (k::g) b -> Ty g k -> Ty g b
subst1t t s = substTy (idSub :: s) t

public export
Wk : {k : Kind} -> {g : Ctx} -> Ty g k -> Ty (a::g) k
Wk t = renameTy DropT t
