module IsoRecursive.CBV.Scoped

import Data.Vect.Elem
import Data.Vect
import Decidable.Equality

public export
Name : Type
Name = String

public export
Names : Nat -> Type
Names n = Vect n Name

mutual
  public export
  data Cmd : Names n -> Names m -> Type where
    C : Term g d -> CoTerm g d -> Cmd g d

  public export
  data Term : Names n -> Names m -> Type where
    Val  : Value g d -> Term g d
    Mu   : (s : Name) -> Cmd g (s::d) -> Term g d

  public export
  data Value : Names n -> Names m -> Type where
    Var  : (s : Name) -> Elem s g -> Value g d
    Pair : Value g d -> Value g d -> Value g d
    Inl : Value g d-> Value g d
    Inr : Value g d-> Value g d
    Triv : Value g d
--    Lam  : (a, b : Name) -> Cmd (a::g) (b::d) -> Value g d
--    FixV : (a : Name) -> Cmd (a::g) (a::d) -> Value g d

  public export
  data CoTerm : Names n -> Names m -> Type where
    CoVar : (s : Name) -> Elem s d -> CoTerm g d
    Mut   : (s : Name) -> Cmd (s::g) d -> CoTerm g d
    MatP : (l, r : Name) -> Cmd (l::r::g) d -> CoTerm g d
    MatS : (l, r : Name) -> Cmd (l::g) d -> Cmd (r::g) d -> CoTerm g d
--    AppC  : Value g d -> CoTerm g d -> CoTerm g d
