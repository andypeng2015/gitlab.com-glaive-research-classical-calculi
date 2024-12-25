module ExpSubst.Polymorphic.CBV.Raw 

public export 
Name : Type 
Name = String 

public export
data Ty : Type where 
  TVar : Name -> Ty
  TCoVar : Name -> Ty
  Zero : Ty
  One  : Ty
  (~>) : Ty -> Ty -> Ty
  (+)  : Ty -> Ty -> Ty
  Ten  : Ty -> Ty -> Ty
  Fix : Name -> Ty -> Ty
  Exists : Name -> Ty -> Ty
--  Bind : Ty g d -> BiEnv g g' d d' -> Ty g' d'

mutual
  public export
  data Cmd : Type where 
    C : Term -> CoTerm -> Cmd
    Let : (Name, Ty) -> Value -> Cmd -> Cmd 
    Let2 : (x, y : (Name, Ty)) -> Value -> Value -> Cmd -> Cmd
--    LetRec : (Name, Ty) -> Value -> Cmd  -> Cmd 

  public export
  data Term : Type where
    Val  : Value -> Term
    Mu   : (Name, Ty) -> Cmd -> Term

  public export
  data Value : Type where
    Var  : Name -> Value
    Pair : Value -> Value -> Value
    Inl  : Value -> Value
    Inr  : Value -> Value
    Triv : Value 
    In   : Value -> Value
    Lam  : (Name, Ty) -> (Name, Ty)
        ->  Cmd -> Value
    Pack : Ty -> Value -> Value 
--    FixV : (Name, Ty) -> Cmd -> Value

  public export
  data CoTerm : Type where
    CoVar : Name -> CoTerm
    Empty : CoTerm
    Mut   : (Name, Ty) -> Cmd -> CoTerm
    MatP  : (Name, Ty) -> (Name, Ty)
        -> Cmd -> CoTerm
    MatS  : (Name, Ty) -> (Name, Ty)
        -> Cmd -> Cmd -> CoTerm 
    AppC  : Value -> CoTerm -> CoTerm
    Out : (Name, Ty) -> (k : Name) -> Cmd -> CoTerm
    Unpack : (Name, Ty) -> (k : Name) -> Cmd -> CoTerm
