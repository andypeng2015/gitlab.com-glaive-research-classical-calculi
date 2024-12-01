module Polymorphic.CBV.Scoped 

import Ctxs.Thin 
import Polymorphic.Ty
import Polymorphic.Ctx
import Data.List.Elem 

public export
Names : Type 
Names = List String 

public export
Name : Type 
Name = String 

mutual 
  public export
  data Cmd : (ks : List Kind) -> (gs, ds : Names) -> Type where
    C : Term ks g d -> CoTerm ks g d -> Cmd ks g d 

  public export
  data Term : (ks : List Kind) -> (gs, ds : Names) -> Type where 
    Val : Value ks g d -> Term ks g d 
    Mu   : (a : Name)  -> Cmd ks g (a::d) -> Term ks g d

  public export
  data Value : (ks : List Kind) -> (gs, ds : Names) -> Type where 
    Var : Elem ks g a -> Value ks gs ds

    -- substitution in Value
    Pack : {k : Kind} -> (ty : Ty ks k) -> Value ks g d  -> Value ks g d
    In   : Value ks g d -> Value ks g d
--    PackF : Value ks g (TApp f a) d -> Value ks g (Exists' f) d

    -- Simply-typed
    Pair : Value ks g d -> Value ks g d -> Value ks g  d
    Inl : Value ks g d -> Value ks g d
    Inr : Value ks g d -> Value ks g d
    Lam  : (a, b : Name) -> Cmd ks (a::g) (b::d) -> Value ks g d
    Triv : Value ks g d

  public export
  data CoTerm : (ks : List Kind) -> (gs, ds : Names) -> Type where 
    Unpack  : (k : Kind) -> (f : Name) -> Cmd (k :: ks) (f :: g) d -> CoTerm ks g d 
    Out   : Cmd ks g d -> CoTerm ks g d

    -- Simply-typed
    CoVar : Elem ks d a -> CoTerm ks g ds
    Empty : CoTerm n g d
    Mut   : (a : Name) -> Cmd ks (a :: g) d -> CoTerm ks g d
    AppC  : Value ks g d -> CoTerm ks g d -> CoTerm ks g  d
    MatP  : (x, y : Name) -> Cmd ks (x::y::g) d -> CoTerm ks g d
