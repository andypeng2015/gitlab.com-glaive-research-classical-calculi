module ExpSubst.Polymorphic.Polar.Raw 

import Data.String 
import ExpSubst.Polymorphic.Polar.Ty 

%default total 

public export 
data Ty : Kind -> Type where 
  TVar : Name -> (k : Kind) -> Ty k
  TCoVar : Name -> (k : Kind) -> Ty k
--  TCoVar : (Name, Kind) -> Ty
  Zero : Ty k
  One  : Ty k 
--  True : Ty 
--  False : Ty 
  NAdd : List (Name, Ty k) -> Ty k
--  Record : List (Name, Ty) -> Ty
  NMult  : List (Ty k) -> Ty k
--  NPar  : List Ty -> Ty
  Mu : Name -> Ty k -> Ty k
--  Nu : Name -> Ty k -> Ty k
  Exists : Name -> Ty k -> Ty k
--  Forall : Name -> Ty -> Ty
--  NotL : Ty -> Ty 
--  NotR : Ty -> Ty 
--  ShiftL : Ty -> Ty 
--  ShiftR : Ty -> Ty

public export
Show (Ty k) where 
--  showPrec d (TVar (s, k)) = s 
--  showPrec d (TCoVar (s, k)) = s 
  showPrec d (TVar s k) = s 
  showPrec d (TCoVar s k) = s 

  showPrec d Zero = "0" 
  showPrec d One = "1" 
  showPrec d (NMult ns) = "nten"
  showPrec d (NAdd vs) = ?v
--  showPrec d (x + y) = showPrec d x ++ " + " ++ showPrec d y  
--  showPrec d (Ten x y) = showPrec d x ++ " * " ++ showPrec d y  
  showPrec d (Mu s x) = "Mu " ++ s ++ " . " ++ showPrec d x 
  showPrec d (Exists s x) = "∃ " ++ s ++ " . " ++ showPrec d x 
--  showPrec d (Nu s x) = "Mu " ++ s ++ " . " ++ showPrec d x 
--  showPrec d (Forall s x) = "∃ " ++ s ++ " . " ++ showPrec d x 
--  showPrec d True = "T"
--  showPrec d False = "F"
--  showPrec d (NPar _)   = "parse later"
--  showPrec d (NotL _)   = "parse later"
--  showPrec d (NotR _)   = "parse later"
--  showPrec d (ShiftL _) = "parse later"
--  showPrec d (ShiftR _) = "parse later"

mutual
  public export
  data Cmd : Kind -> Type where 
    C : Term k -> CoTerm k -> Cmd k
    Let : (Name, Ty Set) -> Value Set -> Cmd Set -> Cmd Set 
    Let2 : (x, y : (Name, Ty k)) -> Value Set -> Value Set -> Cmd Set -> Cmd Set
--    LetRec : (Name, Ty) -> Value -> Cmd -> Cmd 

  public export
  data Term : Kind ->  Type where
    Val  : Value k -> Term k
    Mu' : (Name, Ty k) -> Cmd k -> Term k

  public export
  data Value : Kind ->  Type where
    Var  : Name -> Value k
--    Pair : Value -> Value -> Value
    Pairs : List (Value k) -> Value k
    Inl  : Value k -> Value k
    Inr  : Value k -> Value k
    Triv : Value k 
    In   : Value k -> Value k
    Pack : Ty k -> Value k -> Value k 
--    FixV : (Name, Ty) -> Cmd -> Value

  public export
  data CoTerm : Kind -> Type where
    CoVar : Name -> CoTerm k
    Empty : CoTerm k
    Mut   : (Name, Ty k) -> Cmd k -> CoTerm k
    Split : List (Name, Ty k) -> Cmd k -> CoTerm k
    Case  : List (Name, Ty k, Cmd k) -> CoTerm k 
    AppC  : Value k -> CoTerm k -> CoTerm k
    Out : (Name, Ty k) -> (s : Name) -> Cmd k -> CoTerm k 
    Unpack : (Name, Ty k) -> (s : Name) -> Cmd k -> CoTerm k

mutual
  public export
  Show (Cmd k) where 
    showPrec d (C t c) = assert_total $ show t ++ " =: " ++ show c
    showPrec d (Let c x env) = assert_total $ "Let " ++ show env ++ " in " ++ show c 
    showPrec d (Let2 _ _ _ _ _) = "show for let2 not implemented"

  public export
  Show (Term k) where 
    showPrec d (Val x) = show x 
    showPrec d (Mu' (s, ty) x) = assert_total $ "μ " ++ s ++ " : " ++ show ty ++ " " ++ show x 

  public export
  Show (Value k) where 
    showPrec d (Var s) = s 
    showPrec d (Inl x) = "Left " ++ show x  
    showPrec d (Inr x) = "Right " ++ show x 
    showPrec d (In x) = show x 
    showPrec d (Pack a x) = ?w_4 
    showPrec d Triv = "Triv"
--    showPrec d (Pair x y) = show x ++ " * "  ++ show y
    showPrec d (Pairs ps) = assert_total $ unlines $ map show ps 

  public export
  Show (CoTerm k) where 
    showPrec d (CoVar s) = s 
    showPrec d (Case cmds) = "case " ++ (unlines $ map show cmds) 
    showPrec d (Out sf f x) = ?xl2_2
    showPrec d (Unpack sf f x) = ?xl2_3
    showPrec d (Mut (s, ty) x) = "η " ++ s ++ " : " ++ show ty ++ " " ++ show x 
    showPrec d (AppC x y) = show x ++ " . "  ++ show y
    showPrec d (Split anns z) = "split " ++ (unlines $ map show anns) ++ " " ++ show z 
    showPrec d Empty = "Empty" 


