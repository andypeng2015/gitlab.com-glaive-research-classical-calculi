module Polymorphic.CBV.Term

import Ctxs.KNat
import Ctxs.KFin
import Polymorphic.CBV.Ty
import Ctxs.Run
import Ctxs.ThinNat
import Data.Fin

%default total

--  data Cmd : (n : Nat) -> KNat n -> (m : Nat) -> KNat m -> Type where

mutual
  public export
  data Cmd : (n : Nat) -> KNat n -> (m : Nat) -> KNat m -> Type where
    C : Term n g m d -> CoTerm n g m d -> Cmd n g m d
    Let : (ty : Ty a b) -> Value a g b d -> Cmd a (S g) b d -> Cmd a g b d
    LetRec : (ty : Ty a b) -> Value a (S g) b d -> Cmd a (S g) b d  -> Cmd a g b d

  public export
  data Term : (n : Nat) -> KNat n -> (m : Nat) -> KNat m -> Type where
    Val  : Value n g m d -> Term n g m d
    Mu   : (a : Ty n m) -> Cmd n g m (S d) -> Term n g m d

  public export
  data Value : (n : Nat) -> KNat n -> (m : Nat) -> KNat m -> Type where
    Var : KFin {n} g -> Value n g m d

    In    : Value n g m d  -> Value n g m d
    -- ^do we need f here
    Pack  : (a : Ty n m) ---> {f : Ty (S ks)}
      -> Value n g m d  -> Value n g m d

    Lam : (a, b : Ty n m) -> Cmd n (S g) m (S d) -> Value n g m d
    Inl : Value n g m d -> Value n g m d
    Inr : Value n g m d -> Value n g m d
    Triv : Value n g m d
    Pair : Value n g m d -> Value n g m d -> Value n g m d
    FixV : (a : Ty n m) -> Cmd n (S g) m (S d) -> Value n g m d

  public export
  data CoTerm : (n : Nat) -> KNat n -> (m : Nat) -> KNat m -> Type where
    CoVar : KFin {n=m} d -> CoTerm n g m d

    Out : (f : Ty (S n) m) -> Cmd n (S g) m  d -> CoTerm n g m d
    Unpack : {n, m : Nat} -> {g : KNat n} -> {d : KNat m}
      -> (f : Ty (S n) m) -> Cmd (S n) (S (K g)) m d -> CoTerm n g m d

    Mut   : (a : Ty n m)  -> Cmd n (S g) m d -> CoTerm n g m d
    AppC  : Value n g m d -> CoTerm n g m d -> CoTerm n g m d
    MatP  : (x, y : Ty n m) -> Cmd n (S (S g)) m d -> CoTerm n g m d
    MatS  : (x, y : Ty n m) -> Cmd n (S g) m d -> Cmd n (S g) m d -> CoTerm n g m d
    Empty : CoTerm n g m d
