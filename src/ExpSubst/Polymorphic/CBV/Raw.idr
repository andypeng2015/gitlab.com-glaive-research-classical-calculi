module ExpSubst.Polymorphic.CBV.Raw 
import Data.String 

public export 
Name : Type 
Name = String 

export infixr 5 ~>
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

public export
Show Ty where 
  showPrec d (TVar s) = s 
  showPrec d (TCoVar s) = s 
  showPrec d Zero = "0" 
  showPrec d One = "1" 
  showPrec d (x ~> y) = showPrec d x ++ " ~> " ++ showPrec d y 
  showPrec d (x + y) = showPrec d x ++ " + " ++ showPrec d y  
  showPrec d (Ten x y) = showPrec d x ++ " * " ++ showPrec d y  
  showPrec d (Fix s x) = "Mu " ++ s ++ " . " ++ showPrec d x 
  showPrec d (Exists s x) = "∃ " ++ s ++ " . " ++ showPrec d x 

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
--    Pair : Value -> Value -> Value
    Pairs : List Value -> Value 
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
    Split : List (Name, Ty) -> Cmd -> CoTerm
    Case  : List (Name, Ty, Cmd) -> CoTerm 
    AppC  : Value -> CoTerm -> CoTerm
    Out : (Name, Ty) -> (k : Name) -> Cmd -> CoTerm
    Unpack : (Name, Ty) -> (k : Name) -> Cmd -> CoTerm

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

mutual
  public export
  Show Cmd where 
    showPrec d (C t c) = assert_total $ show t ++ " =: " ++ show c
    showPrec d (Let c x env) = assert_total $ "Let " ++ show env ++ " in " ++ show c 
    showPrec d (Let2 _ _ _ _ _) = "show for let2 not implemented"

  public export
  Show Term where 
    showPrec d (Val x) = show x 
    showPrec d (Mu (s, ty) x) = assert_total $ "μ " ++ s ++ " : " ++ show ty ++ " " ++ show x 

  public export
  Show Value where 
    showPrec d (Var s) = s 
    showPrec d (Inl x) = "Left " ++ show x  
    showPrec d (Inr x) = "Right " ++ show x 
    showPrec d (In x) = show x 
    showPrec d (Pack a x) = ?w_4 
    showPrec d (Lam a b x) = ?xx --show x  
    showPrec d Triv = "Triv"
--    showPrec d (Pair x y) = show x ++ " * "  ++ show y
    showPrec d (Pairs ps) = assert_total $ unlines $ map show ps 

  public export
  Show CoTerm where 
    showPrec d (CoVar s) = s 
    showPrec d (Case cmds) = "case " ++ (unlines $ map show cmds) 
    showPrec d (Out sf f x) = ?xl2_2
    showPrec d (Unpack sf f x) = ?xl2_3
    showPrec d (Mut (s, ty) x) = "η " ++ s ++ " : " ++ show ty ++ " " ++ show x 
    showPrec d (AppC x y) = show x ++ " . "  ++ show y
    showPrec d (Split anns z) = "split " ++ (unlines $ map show anns) ++ " " ++ show z 
    showPrec d Empty = "Empty" 


