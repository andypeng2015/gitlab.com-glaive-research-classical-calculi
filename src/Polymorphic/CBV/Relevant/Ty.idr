module Polymorphic.CBV.Relevant.Ty
import Polymorphic.CBV.Relevant.Cover 

public export
data Ty : Nat -> Type where 
  TVar : Ty (S Z)
  Zero : Ty 0 
  One  : Ty 0 
  Imp  : Cover a b c -> Ty a -> Ty b -> Ty c
  Sum  : Cover a b c -> Ty a -> Ty b -> Ty c
  Ten  : Cover a b c -> Ty a -> Ty b -> Ty c

  Fix : Ty (S n) -> Ty n
  Exists : Ty (S n) -> Ty n
  Forall : Ty (S n) -> Ty n

public export
data Env : Nat -> Nat -> Type where
  Nil    : Env Z Z
  Cons   : Ty s -> Cover d s e -> Env d g' ->  Env e (S g')

public export
actVar : Env n 1 -> Ty n
actVar (Cons x y []) = rewrite (sym $ prjl y) in x 

public export
ext : {n : Nat} -> Env n m -> Env (S n) (S m)
ext sub = Cons TVar (Right idLeft) sub 

public export
cons : {n, n' : Nat} -> Ty n' -> Env n' n -> Env n' (S n)
cons this inThis = Cons this idRelCov inThis

public export
idSub : {g : Nat} -> Env g g 
idSub {g = Z} = Nil 
idSub {g = (S xs)} = ext idSub

public export
substTy : {n : _} -> Env n m -> Ty m -> Ty n 
substTy env TVar  = actVar env  
substTy Nil Zero = Zero 
substTy Nil One = One 
substTy e (Imp c x y)  = ?imps --substTy e x ~> substTy e y 
substTy e (Sum c x y)  = ?sums --substTy e x + substTy e y 
substTy e (Ten c x y)  = ?tens --Ten (substTy e x) (substTy e y)  
substTy e (Fix x)    = Fix    $ (substTy (ext e) x) 
substTy e (Exists x) = Exists $ (substTy (ext e) x) 
substTy e (Forall x) = Forall $ (substTy (ext e) x) 

public export
subst1 : {k, l, m : Nat} -> Cover k l m -> Ty (S k) -> Ty l -> Ty m
subst1 cov inThis this = substTy (Cons this cov idSub ) inThis
