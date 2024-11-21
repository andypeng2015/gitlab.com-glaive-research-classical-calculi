module Polymorphic.Ty 

import Data.List.Elem 

export infixr 5 ~>
export infixr 5 ~~>

public export
data Kind : Type where 
  Set : Kind
  (~~>) : Kind -> Kind -> Kind 

mutual
  public export
  data Ty : List Kind -> Kind -> Type where 
    TVar : Elem a g -> Ty g a 
    Forall : Ty (s :: g) k -> Ty g k 
    Exists : Ty (s :: g) k -> Ty g k 
    Fix : Ty (Set :: g) Set -> Ty g Set 
    Ten : Ty g k -> Ty g k -> Ty g k 
    Sum : Ty g k -> Ty g k -> Ty g k 

    TFun : Ty (s :: g) k -> Ty g (s ~~> k)
    TApp : Ty g (s ~~> k) -> Ty g s -> Ty g k
    (~>) : Ty g s -> Ty g s -> Ty g s 
    One : Ty g Set 

    Forall' : Ty g (k ~~> Set) -> Ty g Set 
    Exists' : Ty g (k ~~> Set) -> Ty g Set 

public export
0 RenTy : List Kind -> List Kind -> Type
RenTy xs ys = {0 x : Kind} -> Elem x xs -> Elem x ys

public export
ext : RenTy g d -> RenTy (b::g) (b::d)
ext _  Here      = Here
ext r (There el) = There (r el)

public export
0 SubstTy : List Kind -> List Kind -> Type
SubstTy g d = {0 x : Kind} -> Elem x g -> Ty d x

public export
renameTy : RenTy g d -> Ty g a -> Ty d a
renameTy r (TVar x) = TVar $ r x
renameTy r (Forall x) = Forall $ renameTy (ext r) x
renameTy r (Fix x) = Fix $ renameTy (ext r) x
renameTy r (t ~> u) = (renameTy r t) ~> (renameTy r u)
renameTy r (Exists t) = Exists $ renameTy (ext r) t
renameTy r (Ten t u) = Ten (renameTy r t) (renameTy r u)
renameTy r (Sum t u) = Sum (renameTy r t) (renameTy r u)
renameTy r (TFun t) = TFun $ renameTy (ext r) t
renameTy r (TApp t u) = TApp (renameTy r t) (renameTy r u)
renameTy r One = One
renameTy r (Forall' t) = Forall' $ renameTy r t
renameTy r (Exists' t) = Exists' $ renameTy r t

public export
exts : SubstTy g d -> SubstTy (b::g) (b::d)
exts _  Here      = TVar Here
exts s (There el) = renameTy There (s el)

public export
substTy : SubstTy g d -> Ty g a -> Ty d a
substTy s (TVar x) = s x
substTy s (Forall t) = Forall $ substTy (exts s) t
substTy s (Fix t) = Fix $ substTy (exts s) t
substTy s (t ~> u) = (substTy s t) ~> (substTy s u)
substTy r (Exists t) = Exists $ substTy (exts r) t
substTy r (Ten t u) = Ten (substTy r t) (substTy r u)
substTy r (Sum t u) = Sum (substTy r t) (substTy r u)
substTy r (TFun t) = TFun $ substTy (exts r) t
substTy r (TApp t u) = TApp (substTy r t) (substTy r u)
substTy r One = One
substTy r (Forall' t) = Forall' $ substTy r t
substTy r (Exists' t) = Exists' $ substTy r t

public export
subst1 : {k : Kind} -> Ty (k::g) b -> Ty g k -> Ty g b
subst1 t s = substTy go t
  where
  go : SubstTy (k::g) g
  go  Here      = s
  go (There el) = TVar el

public export
Wk : {k : Kind} -> Ty g k -> Ty (a::g) k
Wk t = renameTy There t

-- Example 2.5 (Impredicative encodings): https://www.cse.chalmers.se/~abela/diss.pdf
-- x, +, exists 

Prod : Ty g (Set ~~> (Set ~~> Set))
Prod = 
  TFun (TFun $ Forall $ 
    (TVar Here ~> (TVar (There Here) ~> TVar (There (There Here)))))
  
