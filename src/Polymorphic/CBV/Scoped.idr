module Polymorphic.CBV.Scoped

import Ctxs.Ctx1
import Data.List.Elem
import Data.Vect
import Ctxs.KNat

public export
Name : Type
Name = String

public export
TyNames : Nat -> Type
TyNames n = Vect n Name

--data Ctx1 : Ctx -> Type where
--  Nil : Ctx1 []
--  (::) : Name -> Ctx1 g -> Ctx1 g
--  (:::) : (k : Name) -> Ctx1 g -> Ctx1 (k :: g)

public export
data Vect1 : (a : Type) -> KNat n -> Vect n a -> Type where
  Nil : Vect1 a Z []
  (::) : a -> Vect1 a kn v -> Vect1 a (S kn) v
  (:::) : (k : a) -> Vect1 a kn v -> Vect1 a (K kn) (k::v)

-- TODO: change Triangular to work with Vect1 instead of KindNat - i think that might do the trick?
-- Wait, Vect1 might need to be refactored to be like Triangular...
-- if I'm correct, then Triangular would work for both NestedString contexts, and for Well-typed contexts
-- data Triangular : (n : Nat) -> KindNat n -> Type where
--   Nil1 : Triangular 0 Z
--   Cons1 : Ty n -> Triangular n kn -> Triangular n (S kn)
--   ConsK : Triangular n k -> Triangular (S n) (K k)

public export
Names : KNat n -> Vect n Name -> Type
Names kn v = Vect1 Name kn v

mutual
  public export
  data Cmd : Names kn ls -> Names km rs -> Type where
    C : Term g d -> Match g d -> Cmd g d

  public export
  data Term : Names kn ls -> Names km rs -> Type where
    Val : Value g d -> Term g d
    Mu  : (s : String) -> Cmd {kn, km=S km, ls, rs} g (s :: d) -> Term {kn, km, ls, rs} g d

  public export
  data Value : Names kn ls -> Names km rs -> Type where
--    Var : {s : String} -> Map1 {ks} s k g -> Value {ls=ks, rs} g d
    Pair  : Value g d -> Value g d -> Value g d
    Inl   : Value g d -> Value g d
    Inr   : Value g d -> Value g d
    Triv  : Value g d
    Pack  : Value g d -> Value g d
    In   :  Value g d -> Value g d

  public export
  data Match : Names kn ls -> Names km rs -> Type where
--    CoVar  : {s : String} -> Map1 {ks} s k d -> Match {ls, rs=ks} g d
    Mut     : (s : Name) -> Cmd {kn = S kn, km, ls, rs} (s::g) d -> Match {kn, km, ls, rs} g d
    MatP    : (sa, sb : Name) -> Cmd {kn = S (S kn), km, ls, rs} (sa::sb::g) d  -> Match {kn, km, ls, rs} g d
    MatS    : (sa, sb : Name) -> Cmd {kn = S kn, km, ls, rs} (sa::g) d -> Cmd {kn = S kn, km, ls, rs} (sb::g) d -> Match {kn, km, ls, rs} g d
--    Unpack  : (sf, sk : String) -> Cmd {ls=sk::ls', rs} (sf :: sk ::: g) d -> Match {ls=ls', rs} g d
--    Out     : (sf, sk : String) -> Cmd {ls, rs} (sf :: g) d -> Match {ls, rs} g d