module Polymorphic.CBV.Scoped.Raw
import Polymorphic.CBV.Scoped.Ty

public export
Name : Type 
Name = String 

public export
data Ty : Type where 
  TVar : Name -> Ty
  Zero : Ty
  One  : Ty
  (~>) : Ty -> Ty -> Ty
  (+)  : Ty -> Ty -> Ty
  Ten  : Ty -> Ty -> Ty

  Fix    : Name -> Ty -> Ty
  Exists : Name -> Ty -> Ty

mutual
  public export
  data Cmd : Type where 
    C : Term -> CoTerm -> Cmd
    Let : (a : Name) -> (a' : Ty) -> Value -> Cmd -> Cmd 
    LetRec : (a : Name) -> (a' : Ty) -> Value -> Cmd  -> Cmd 

  public export
  data Term : Type where
    Val  : Value -> Term
    Mu   : Name -> Ty -> Cmd -> Term

  public export
  data Value : Type where
    Var  : Name -> Value
    Pair : Value -> Value -> Value
    Inl  : Value -> Value
    Inr  : Value -> Value
    Triv : Value 
    In   : Value -> Value

    Lam  : (a : Name) -> (a' : Ty) -> (b : Name) -> (b' : Ty) 
        ->  Cmd -> Value
    FixV : (a : Name) -> (a' : Ty) -> Cmd -> Value
    Pack : Ty -> Value -> Value 

  public export
  data CoTerm : Type where
    CoVar : Name -> CoTerm
    Empty : CoTerm
    Mut   : (a : Name) -> (a' : Ty) -> Cmd -> CoTerm
    MatP  :  (a : Name) -> (a' : Ty) -> (b : Name) -> (b' : Ty) 
        -> Cmd -> CoTerm
    MatS  :  (a : Name) -> (a' : Ty) -> (b : Name) -> (b' : Ty) 
        -> Cmd -> Cmd -> CoTerm 
    AppC  : Value -> CoTerm -> CoTerm
    Out : (a : Name) -> (ty : Ty) -> Cmd -> CoTerm
    Unpack : (a : Name) -> (ty : Ty) -> Cmd -> CoTerm

public export
FromString Ty where 
  fromString s = TVar s 

public export
FromString Value where 
  fromString s = Var s 

public export
FromString Term where 
  fromString s = Val $ Var s 

public export
FromString CoTerm where 
  fromString s = CoVar s 

