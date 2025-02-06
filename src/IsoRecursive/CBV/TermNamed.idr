module IsoRecursive.CBV.TermNamed
import Data.Fin
import Ctxs.Run
import Data.Vect
import Data.Vect.Elem
import Data.List.Elem
import Data.Vect.Quantifiers

-- Version where we use All at the type-level to track type-contexts

-- Version with Vect for TyCtx
--Ctx : Nat -> Type
--Ctx n = Vect n String
--
--public export
--data Ty : (Ctx a, Ctx b) -> Type where

public export
Ctx : Type
Ctx = List String

public export
data Ty : (Ctx, Ctx) -> Type where
  TVar : Elem s a -> Ty (a, b)
  One  : Ty (a, b)
  Imp  : Ty (a, b) -> Ty (a, b) -> Ty (a, b)
  Ten  : Ty (a, b) -> Ty (a, b) -> Ty (a, b)
  Sum  : Ty (a, b) -> Ty (a, b) -> Ty (a, b)
  Fix  : Ty (s :: n, m) -> Ty (a, b)

public export
data IxElem : Ty (a, b) -> All Ty ns -> Type where
--  Here : IxElem ty

public export
NamedCtxs : (n : Nat) -> Vect n (Ctx, Ctx) -> Type
NamedCtxs n ns = (Vect n String, All {n} Ty ns)

mutual
  public export
  data Cmd : NamedCtxs n ns -> NamedCtxs m ms -> Type where
    C : {ty : Ty (a, b)} -> Term {ns, ms} g ty d -> CoTerm {ns, ms} g ty d -> Cmd {ns, ms} g d

  public export
  data Term : NamedCtxs n ns -> Ty (a, b) -> NamedCtxs m ms -> Type where
    Val  : Value g a d -> Term g a d
    Mu   : (s : String) -> {ty : Ty (a, b)}
        -> Cmd {n, m=S m, ns, ms=((a, b)::ms)} g (s::dns, ty::dtys) -> Term {ns, ms, n, m} g ty (dns, dtys)

  public export
  data Value : NamedCtxs n ns -> Ty (a, b) -> NamedCtxs m ms ->  Type where
--    Var  : IxElem a g -> Value g a d
    Pair : Value g a d -> Value g b d -> Value g (Ten a b) d
    Inl : {x, y : Ty (a, b)} -> Value {ns, ms} g x d -> Value {ns, ms} g (Sum x y) d
    Inr : {x, y : Ty (a, b)} -> Value {ns, ms} g y d -> Value {ns, ms} g (Sum x y) d
    Triv : Value g One d
    In   : {f : Ty (s :: n, m)} -> Value {ns, ms} g (?subst1t' f (Fix f)) d  -> Value {ns, ms} g (Fix f) d

  public export
  data CoTerm :  NamedCtxs n ns -> Ty (a, b) -> NamedCtxs m ms -> Type where
--    CoVar : IxElem a d -> CoTerm g a d
    Mut   : (s : String) -> {ty : Ty (a, b)} -> Cmd {n=S n, m, ns=(a,b)::ns, ms} (s::gns, ty::gtys) d -> CoTerm {n, m, ns, ms} (gns, gtys) ty d
--    MatP  : (sa, sb : String) -> {x, y : Ty (a, b)} -> Cmd (x :: y :: g) d -> CoTerm g (Ten x y) d
--    MatS  : (sa, sb : String) -> {x, y : Ty (a, b)} -> Cmd (x::g) d -> Cmd (y::g) d -> CoTerm g (Sum x y) d
--    Out   : Cmd ((?subst1t f (Fix f)) :: g) d -> CoTerm g (Fix f) d


namespace BVec
  data BVec : Type -> Nat -> Type where
    Nil : BVec t n
    (::) : t -> BVec t n -> BVec t (S n)

  ex : BVec Nat 2
  ex = [2, 3]

  embed : BVec a n -> BVec a (S n)
  embed [] = []
  embed (x :: y) = x :: embed y

namespace Support
  data BVec : Type -> Nat -> Nat -> Type where
    Nil : BVec t supp Z
    (::) : t -> BVec t supp m -> BVec t (S supp) (S m)

namespace WithVec
  data BVec : Type -> Nat -> Type where
    Vec : Vect n a -> BVec a n
    Embed : BVec a n -> BVec a (S n)

  ex : BVec Nat 2
  ex = Vec [2, 3]

  Cons : Nat -> BVec Nat n -> BVec Nat (S n)
  Cons n (Vec xs)  = Vec (n::xs)
  Cons n (Embed x) = Embed $ Cons n x
