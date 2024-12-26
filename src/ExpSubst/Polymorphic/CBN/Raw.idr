module ExpSubst.Polymorphic.CBN.Raw 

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
  (&&) : Ty -> Ty -> Ty
  Par  : Ty -> Ty -> Ty
  Nu : Name -> Ty -> Ty
  Forall : Name -> Ty -> Ty
--  Bind : Ty g d -> BiEnv g g' d d' -> Ty g' d'

mutual
  public export
  data Cmd : Type where 
    C : Term -> CoTerm -> Cmd
    Let : (Name, Ty) -> Stack -> Cmd -> Cmd 
    Let2 : (x, y : (Name, Ty)) -> Stack -> Stack -> Cmd -> Cmd
--    LetRec : (Name, Ty) -> Stack -> Cmd  -> Cmd 

  public export
  data CoTerm : Type where
    Stk  : Stack -> CoTerm
    Mu   : (Name, Ty) -> Cmd -> CoTerm

  public export
  data Stack : Type where
    CoVar : Name -> Stack
    Para : Stack -> Stack -> Stack
    Fst : Stack -> Stack
    Snd : Stack -> Stack
    Empty : Stack 
    Out : Stack -> Stack
    TLam : Ty -> Stack -> Stack 
    AppC : Term -> Stack -> Stack

  public export
  data Term : Type where
    Var : Name -> Term
    Mut : (Name, Ty) -> Cmd -> Term
    MatR  : (Name, Ty) -> (Name, Ty)
        -> Cmd -> Cmd -> Term
    MatPar : (Name, Ty) -> (Name, Ty)
        -> Cmd -> Term 
    Lam  : (Name, Ty) -> (Name, Ty)
        -> Cmd -> Term
    In : (Name, Ty) -> (k : Name) -> Cmd -> Term
    RTLam : (Name, Ty) -> (k : Name) -> Cmd -> Term

public export
FromString Ty where 
  fromString s = TVar s 

public export
FromString Stack where 
  fromString s = CoVar s 

public export
FromString CoTerm where 
  fromString s = Stk $ CoVar s 

public export
FromString Term where 
  fromString s = Var s 
