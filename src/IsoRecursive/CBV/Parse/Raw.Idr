module IsoRecursive.CBV.Parse.Raw

import IsoRecursive.CBV.Ty 

import Data.List.Elem

public export
Name : Type 
Name = String 

-- Surface Syntax 
mutual
  public export
  data Cmd : Type where 
    C : Term -> CoTerm -> Cmd

  public export
  data Term : Type where
    Val  : Value -> Term
    Mu   : Name -> Cmd -> Term

  public export
  data Value : Type where
    Var  : Name -> Value
    Pair : Value -> Value -> Value
    Inl  : Value -> Value
    Inr  : Value -> Value
    Lam  : (a, b : Name) -> Cmd -> Value
    FixV : (a : Name) -> Cmd -> Value
    Triv : Value 
    In   : Value  -> Value

  public export
  data CoTerm : Type where
    CoVar : Name -> CoTerm
    Empty : CoTerm
    Mut   : (a : Name) -> Cmd -> CoTerm
    MatP  : (x, y : Name) -> Cmd -> CoTerm
    MatS  : (x, y : Name) -> Cmd -> Cmd -> CoTerm 
    AppC  : Value -> CoTerm -> CoTerm
    Out : (ty : Ty (S n)) -> Cmd -> CoTerm

public export
FromString Value where 
  fromString s = Var s 

public export
FromString Term where 
  fromString s = Val $ Var s 

public export
FromString CoTerm where 
  fromString s = CoVar s 
