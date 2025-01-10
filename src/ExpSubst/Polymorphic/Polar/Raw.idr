module ExpSubst.Polymorphic.Polar.Raw 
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
  Variant : List (Name, Ty) -> Ty
  NTen  : List Ty -> Ty
  Mu : Name -> Ty -> Ty
  Exists : Name -> Ty -> Ty
  Nu : Name -> Ty -> Ty
  Forall : Name -> Ty -> Ty

public export
Show Ty where 
  showPrec d (TVar s) = s 
  showPrec d (TCoVar s) = s 
  showPrec d Zero = "0" 
  showPrec d One = "1" 
  showPrec d (NTen ns) = ?nten
  showPrec d (Variant vs) = ?v
  showPrec d (x ~> y) = showPrec d x ++ " ~> " ++ showPrec d y 
--  showPrec d (x + y) = showPrec d x ++ " + " ++ showPrec d y  
--  showPrec d (Ten x y) = showPrec d x ++ " * " ++ showPrec d y  
  showPrec d (Mu s x) = "Mu " ++ s ++ " . " ++ showPrec d x 
  showPrec d (Exists s x) = "∃ " ++ s ++ " . " ++ showPrec d x 
  showPrec d (Nu s x) = "Mu " ++ s ++ " . " ++ showPrec d x 
  showPrec d (Forall s x) = "∃ " ++ s ++ " . " ++ showPrec d x 
