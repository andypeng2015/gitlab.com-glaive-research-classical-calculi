module ExpSubst.Polymorphic.Polar.Raw

import Data.String
import ExpSubst.Polymorphic.Polar.Kind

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
  Not : {op : Kind} -> Dual op k -> Ty op -> Ty k

--  Forall : Name -> Ty -> Ty
--  NotL : Ty -> Ty
--  NotR : Ty -> Ty
--  ShiftL : Ty -> Ty
--  ShiftR : Ty -> Ty

public export
{k : Kind} -> Show (Ty k) where
--  showPrec d (TVar (s, k)) = s
--  showPrec d (TCoVar (s, k)) = s
  showPrec d (TVar s k) = s
  showPrec d (TCoVar s k) = s

  showPrec {k=Set} d Zero = "0"
  showPrec {k=Op} d Zero = "F"
  showPrec d One = "1"
  showPrec d (Not prf t) = "nots"
  showPrec d (NMult ns) = "nten"
  showPrec d (NAdd vs) ="show Case"
--  showPrec d (x + y) = showPrec d x ++ " + " ++ showPrec d y
--  showPrec d (Ten x y) = showPrec d x ++ " * " ++ showPrec d y
  showPrec {k=Set} d (Mu s x) = "Mu " ++ s ++ " . " ++ showPrec d x
  showPrec {k=Op} d (Mu s x) = "Nu " ++ s ++ " . " ++ showPrec d x
  showPrec d (Exists s x) = "∃ " ++ s ++ " . " ++ showPrec d x

mutual
  public export
  data Cmd : (k : Kind) -> Type where
    C : {k : Kind} -> Term k -> CoTerm k -> Cmd k
    Let : (Name, Ty k) -> Value k -> Cmd k -> Cmd k
    With1 : Cmd k -> (Name, Ty k) -> CoTerm k -> Cmd k
    Let2 : (x, y : (Name, Ty k)) -> Value Set -> Value Set -> Cmd Set -> Cmd Set

    VarC : Name -> Cmd k

--    LetRec : (Name, Ty) -> Value -> Cmd -> Cmd

  public export
  data Term : Kind ->  Type where
    Val  : Value k -> Term k
    Mu' : (Name, Ty k) -> Cmd k -> Term k

  public export
  data Value : Kind -> Type where
    Var  : Name -> Value k
    Pairs : List (Value k) -> Value k
    Inl  : Value k -> Value k
    Inr  : Value k -> Value k
    Triv : Value k
    In   : Value k -> Value k
    Pack : Ty k -> Value k -> Value k
    Neg : {op : Kind} -> Dual op k -> Value op -> Value k
    Down : {op : Kind} -> Dual op k -> CoTerm op -> Value k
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
    MatNeg : {op : Kind} -> Dual op k -> (Name, Ty op) -> Cmd op -> CoTerm k
    MatDown : {op : Kind} -> Dual op k -> (Name, Ty op) -> Cmd op -> CoTerm k

mutual
  public export
  {k : Kind} -> Show (Cmd k) where
    showPrec d (C t c) = assert_total $ show t ++ " =: " ++ show c
    showPrec d (Let (s, ty) v cmd) = assert_total $ "Let (" ++ s ++ " : " ++ show ty ++ ") = " ++ show v ++ " in " ++ show cmd
    showPrec d (Let2 _ _ _ _ _) = "show for let2 not implemented"
    showPrec d (With1 _ _ _) = "showWith"
    showPrec d (VarC c) = c

  public export
  {k : Kind} -> Show (Term k) where
    showPrec d (Val x) = show x
    showPrec d (Mu' (s, ty) x) = assert_total $ "μ " ++ s ++ " : " ++ show ty ++ " " ++ show x

  public export
  {k : Kind} -> Show (Value k) where
    showPrec d (Var str) = str
    showPrec d (Inl x) = "Left " ++ show x
    showPrec d (Inr x) = "Right " ++ show x
    showPrec d (In x) = show x
    showPrec d (Pack a x) = "pack show"
    showPrec d Triv = "()"
--    showPrec d (Pair x y) = show x ++ " * "  ++ show y
    showPrec d (Pairs ps) = assert_total $ unlines $ map show ps
    showPrec d (Neg prf v) = "neg " ++ show v
    showPrec d (Down prf v) = assert_total $ "down " ++ show v

  public export
  {k : Kind} -> Show (CoTerm k) where
    showPrec d (CoVar s) = s
    showPrec d (Case cmds) = "case " ++ (unlines $ map show cmds)
    showPrec d (Out sf f x) = "show out"
    showPrec d (Unpack sf f x) = "show unpack"
    showPrec d (Mut (s, ty) x) = "η " ++ s ++ " : " ++ show ty ++ " " ++ show x
    showPrec d (AppC x y) = show x ++ " . "  ++ show y
    showPrec d (Split anns z) = "split " ++ (unlines $ map show anns) ++ " " ++ show z
    showPrec d Empty = "Empty"
    showPrec _ (MatNeg _ (s, ty) cmd) = "neg " ++ show s ++ " . " ++ show cmd
    showPrec _ (MatDown _ (s, ty) cmd) = "neg " ++ show s ++ " . " ++ show cmd
