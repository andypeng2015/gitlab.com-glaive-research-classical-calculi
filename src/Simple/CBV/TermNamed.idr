module Simple.CBV.TermNamed

import Simple.CBV.Ty

import Data.List.Elem
import Ctxs.SubList
import Ctxs.Map
import Data.Vect

-- unzipped list
public export
NamedCtx : Nat -> Type
NamedCtx n = (Vect n String, Vect n Ty)

public export
data Elem2 : a -> b -> Vect n a -> Vect n b -> Type where
  Here : Elem2 a b (a::as) (b::bs)
  There : Elem2 a b as bs -> Elem2 a b (x::as) (y::bs)

mutual
  public export
  data Cmd : NamedCtx n -> NamedCtx m -> Type where
    C : {a : Ty} -> Term g a d -> CoTerm g a d -> Cmd g d

  public export
  data Term : NamedCtx n -> Ty -> NamedCtx m -> Type where
    Val  : Value g a d  -> Term g a d
    Mu   : (s : String) -> Cmd g (s::ns, a::tys) -> Term g a (ns, tys)

  public export
  data Value : NamedCtx n -> Ty -> NamedCtx m -> Type where
    Var  : {s : String} -> Elem2 s a ns g -> Value (ns, g) a d
    Pair : Value g a d -> Value g b d -> Value g (Ten a b) d
    Inl : {x, y : Ty} -> Value g x d -> Value g (Sum x y) d
    Inr : {x, y : Ty} -> Value g y d -> Value g (Sum x y) d
    Triv : Value g One d

  public export
  data CoTerm : NamedCtx n -> Ty -> NamedCtx m -> Type where
    CoVar : {s : String} -> Elem2 s a ns d -> CoTerm g a (ns, d)
    Mut   : (s : String) -> Cmd (s :: ns, a::g) d -> CoTerm (ns, g) a d
    MatP  : (x, y : String) -> Cmd (x::y::ns, a::b::gtys) d -> CoTerm (ns, gtys) (Ten a b) d
    MatS  : (x, y : String) -> Cmd (x::ns, xty::gtys) d -> Cmd (y::ns, yty::gtys) d -> CoTerm (ns, gtys) (Sum xty yty) d

{- Single list
public export
NamedCtx : Type
NamedCtx = List (String, Ty)

mutual
  public export
  data Cmd : NamedCtx -> NamedCtx -> Type where
    C : {a : Ty} -> Term g a d -> CoTerm g a d -> Cmd g d

  public export
  data Term : NamedCtx -> Ty -> NamedCtx -> Type where
    Val  : Value g a d  -> Term g a d
    Mu   : (s : String) -> Cmd g ((s, a)::d) -> Term g a d

  public export
  data Value : NamedCtx -> Ty -> NamedCtx -> Type where
    Var  : {s : String} -> Elem (s, a) g -> Value g a d
    Pair : Value g a d -> Value g b d -> Value g (Ten a b) d
    Inl : {x, y : Ty} -> Value g x d -> Value g (Sum x y) d
    Inr : {x, y : Ty} -> Value g y d -> Value g (Sum x y) d

  public export
  data CoTerm : NamedCtx -> Ty -> NamedCtx -> Type where
    CoVar : Elem (s, a) d -> CoTerm g a d
    Mut   : (s : String) -> Cmd ((s, a)::g) d -> CoTerm g a d
