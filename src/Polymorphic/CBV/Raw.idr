module Polymorphic.CBV.Raw
import Polymorphic.CBV.Ty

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

public export
Show Ty where
  showPrec d (TVar str) = str 
  showPrec d Zero = "0" 
  showPrec d One = "1" 
  showPrec d (x ~> y) = ?what_3 
  showPrec d (x + y) = ?what_4 
  showPrec d (Ten x y) = ?what_5 
  showPrec d (Fix str x) = ?what_6 
  showPrec d (Exists str x) = ?what_7 

--  showPrec d (App e1 e2) = showParens (d == App) (showPrec (User 0) e1 ++ " " ++ showPrec App e2)
--  showPrec d (Abs v e) = showParens (d > Open) ("\\" ++ v ++ "." ++ show e)
--  showPrec d (Var v) = v

mutual
  public export
  data Cmd : Type where 
    C : Term -> CoTerm -> Cmd
    Let : (Name, Ty) -> Value -> Cmd -> Cmd 
    LetRec : (Name, Ty) -> Value -> Cmd  -> Cmd 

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
    FixV : (Name, Ty) -> Cmd -> Value
    Pack : Ty -> Value -> Value 

  public export
  data CoTerm : Type where
    CoVar : Name -> CoTerm
    Empty : CoTerm
    Mut   : (Name, Ty) -> Cmd -> CoTerm
    MatP  :  (Name, Ty) -> (Name, Ty)
        -> Cmd -> CoTerm
    MatS  :  (Name, Ty) -> (Name, Ty)
        -> Cmd -> Cmd -> CoTerm 
    AppC  : Value -> CoTerm -> CoTerm
    Out : (Name, Ty) -> Cmd -> CoTerm
    Unpack : (Name, Ty) -> Cmd -> CoTerm

mutual
  public export 
  Show Cmd where
    showPrec d (C e1 e2) = showParens (d == App) (showPrec (User 0) e1 ++ " " ++ showPrec App e2)
    showPrec d (Let _ _ _) = ?showPrec_missing_case_1
    showPrec d (LetRec _ _ _) = ?showPrec_missing_case_2

  Show Term where 
    showPrec d (Val x) = "Val " ++ showPrec d x
    showPrec d (Mu x y) = ?x1_1

  Show Value where 
    showPrec d (Var v) = v
    showPrec d (Pair x y) = ?v2_1
    showPrec d (Inl x) = ?v2_2
    showPrec d (Inr x) = ?v2_3
    showPrec d Triv = "Triv"
    showPrec d (In x) = ?v2_5
    showPrec d (Lam x y z) = ?v2_6
    showPrec d (FixV x y) = ?v2_7
    showPrec d (Pack x y) = ?v2_8

  Show CoTerm where 
    showPrec d (CoVar str) = ?v3_0
    showPrec d Empty = "Empty"
    showPrec d (Mut x y) = ?v3_2
    showPrec d (MatP x y z) = ?v3_3
    showPrec d (MatS x y z w) = ?v3_4
    showPrec d (AppC x y) = ?v3_5
    showPrec d (Out x y) = ?v3_6
    showPrec d (Unpack x y) = ?v3_7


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

