module Polymorphic.Polarised.Spec

import Ctxs.Thin 
import Polymorphic.Ctx
import Data.List.Elem 
import Ctxs.Run 

data Kind : Type where 
  Set : Kind 
  Op : Kind 
  KProd : Kind -> Kind -> Kind 
  KFun : Kind -> Kind -> Kind 

data Ty : List Kind -> Kind -> List Kind -> Type where 
  TVar   : Elem a g -> Ty g a d
  TCoVar : Elem a d -> Ty g a d 
  Zero : Ty g k d
  One  : Ty g k d
  (~>) : Ty g k d -> Ty g k d -> Ty g k d
  (+)  : Ty g k d -> Ty g k d -> Ty g k d
  Ten  : Ty g k d -> Ty g k d -> Ty g k d
  Fix    : Ty (k :: g) k d -> Ty g k d
  Exists : Ty (s :: g) k d -> Ty g k d
  Forall : Ty g k (s :: d) -> Ty g k d


Ctx : Type 
Ctx = List Kind 

data Ctx1 : List Kind -> Type where 
  Nil   : Ctx1 []
  (::)  : Ty a k b -> Ctx1 g -> Ctx1 g 
  (:::) : (k : Kind) -> Ctx1 g -> Ctx1 (k :: g)

mutual
  public export
  data Cmd : (as, bs : Ctx) -> Ctx1 as -> Ctx1 bs -> Type where
    C :  Term as bs g ty d -> CoTerm as bs g ty d -> Cmd as bs g d 

  public export
  data Term : (as, bs : Ctx) -> Ctx1 as -> Ty as k bs -> Ctx1 bs -> Type where 
    Val : Value as bs g a d  -> Term as bs g a d 
    Mu  : Cmd as bs g (a::d) -> Term as bs g a d

  public export
  data Value : (as, bs : Ctx) -> Ctx1 as -> Ty as k bs -> Ctx1 bs -> Type where 
--    Var : Elem ks g a -> Value ks ns g a d

--    Pack  : (a : Ty as (s::bs)) -> {f : Ty (s :: ks) k} 
--      -> Value ks as g (?subst1t f a) d  -> Value ks as g (Exists s f) d
--    In   : (f : Ty (Set :: ks) Set) -> Value ks as g (subst1t f (Fix f)) d -> Value ks as g (Fix f) d

    -- Simply-typed
    Pair : Value ks as g a d -> Value ks as g b d -> Value ks as g (Ten a b) d
    Inl : Value as bs g x d -> Value as bs g (x + y) d
    Inr : Value as bs g y d -> Value as bs g (x + y) d
    Triv : Value as ks g One d

  public export
  data CoTerm : (as, bs : Ctx) -> Ctx1 as -> Ty as k bs -> Ctx1 bs -> Type where 
--    CoVar : Elem ks d a -> CoTerm ns ks g a d
--    Unpack  : {f : Ty (k::as) s} 
--            -> Cmd (k::as) bs (f :: k ::: g) d -> CoTerm as bs g (Exists k f) d 

--    Out   : Cmd as bs (?subst1t' f (Fix Set f) :: g) d -> CoTerm as bs g (Fix Set f) d

    -- Simply-typed
--    Empty : CoTerm n g ty d
    Mut   : Cmd as bs (a :: g) d -> CoTerm as bs g a d
    AppC  : Value as ks g a d -> CoTerm as ks g b d -> CoTerm as ks g (a ~> b) d
    MatP  : Cmd as bs (x::y::g) d -> CoTerm as bs g (Ten x y) d


reduce : Cmd as bs g d -> Run (Cmd as bs g d) --(Value as bs g d)
reduce (C (Val x) y) = ?what_1 
reduce (C (Mu x) y) = ?what_2 