module Polymorphic.CBV.Spec

import Ctxs.Thin
import Polymorphic.Ty
import Polymorphic.Ctx
import Data.List.Elem

mutual
  public export
  data Cmd : (ks : List Kind) -> Ctx ks -> Ctx ks -> Type where
    C : {ty : Ty ks s} -> Term ks g ty d -> CoTerm ks g ty d -> Cmd ks g d

  public export
  data Term : (ks : List Kind) -> Ctx ks -> Ty ks k -> Ctx ks -> Type where
    Val : Value ks g a d   -> Term ks g a d
    Mu  : Cmd ks g (a::d) -> Term ks g a d

  public export
  data Value : (ks : List Kind) -> Ctx ks -> Ty ks k -> Ctx ks -> Type where
    Var : Elem ks g a -> Value ks g a d

    -- substitution in Value
    Pack  : (a : Ty ks s) -> {f : Ty (s :: ks) k}
      -> Value ks g (subst1t f a) d  -> Value ks g (Exists s f) d
    In   : (f : Ty (Set :: ks) Set) -> Value ks g (subst1t f (Fix f)) d -> Value ks g (Fix f) d
--    PackF : Value ks g (TApp f a) d -> Value ks g (Exists' f) d

    -- Simply-typed
    Pair : Value ks g a d -> Value ks g b d -> Value ks g (Ten a b) d

    Inl : {x, y : Ty ks k} -> Value ks g x d -> Value ks g (Sum x y) d
    Inr : {x, y : Ty ks k} -> Value ks g y d -> Value ks g (Sum x y) d
    Lam  : Cmd ks (a::g) (b::d) -> Value ks g (a ~> b) d
    Triv : Value ks g One d

  public export
  data CoTerm : (ks : List Kind) -> Ctx ks -> Ty ks k -> Ctx ks -> Type where
    Unpack  : {f : Ty (k::ks) s}
            -> Cmd (k :: ks) (f :: k ::: g) (k:::d) -> CoTerm ks g (Exists k f) d
    Out   : Cmd ks (subst1t f (Fix f) :: g) d -> CoTerm ks g (Fix f) d
    Iter  : Cmd ks (subst1t f b :: g) d -> CoTerm ks g (Fix f) d
    Iter' : Cmd ks (subst1t f b :: g) (b::d) -> CoTerm ks g (Fix f) d
    -- this version might actually be inferrable?

    -- Simply-typed
    CoVar : Elem ks d a -> CoTerm ks g a d
    Empty : CoTerm n g ty d
    Mut   : Cmd ks (a :: g) d -> CoTerm ks g a d
    AppC  : Value ks g a d -> CoTerm ks g b d -> CoTerm ks g (a ~> b) d
    MatP  : {x, y : Ty ks k} -> Cmd ks (x::y::g) d -> CoTerm ks g (Ten x y) d
--    UnpackF : {f : Ty ks (s~~>Set)} -> Cmd ks (TApp f a :: g) d -> CoTerm ks g (Exists' f) d

    CoIter : Cmd ks (b::g) (subst1t f b :: d) -> CoTerm ks g (Fix f) d
--  Figure 3.2: iteration https://repository.ubn.ru.nl/bitstream/handle/2066/190323/190323.pdf
