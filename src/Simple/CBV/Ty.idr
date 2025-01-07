module Simple.CBV.Ty 
import Decidable.Equality 
import Control.Function

public export
data Ty : Type where 
  Imp : Ty -> Ty -> Ty 
  NTen : List Ty -> Ty 
  NSum : List Ty -> Ty 
  Variant : List (String, Ty) -> Ty 
  NAT : Ty
  LIST : Ty 

public export
One : Ty 
One = NTen [] 

public export
Zero : Ty 
Zero = NSum [] 

{-
data TyEq : Ty -> Ty -> Type where
  One' : TyEq One One
  NAT' : TyEq NAT NAT
  LIST' : TyEq LIST LIST
  Imp' : TyEq (Imp a b) (Imp c d)
  Sum' : TyEq (Sum a b) (Sum c d)
  Ten' : TyEq (Ten a b) (Ten c d)

view : (a, b : Ty) -> Maybe (TyEq a b)
view One One = Just One'
view NAT NAT = Just NAT'
view LIST LIST = Just LIST'
view (Imp x y) (Imp x' y') = Just Imp' 
view (Sum x y) (Sum x' y') = Just Sum' 
view (Ten x y) (Ten x' y') = Just Ten' 
view _ _ = Nothing 

viewDiag : (t : Ty) -> Not (view t t = Nothing)
viewDiag One = absurd
viewDiag NAT = absurd
viewDiag LIST = absurd
viewDiag (Imp x y) = absurd 
viewDiag (Ten x y) = absurd 
viewDiag (Sum x y) = absurd 

public export
Biinjective Imp where 
  biinjective Refl = (Refl, Refl) 

public export
Biinjective Sum where 
  biinjective Refl = (Refl, Refl) 

public export
Biinjective Ten where 
  biinjective Refl = (Refl, Refl) 

public export
DecEq Ty where 
  decEq a b with (view a b)
    decEq One One | (Just One') = Yes Refl 
    decEq NAT NAT | (Just NAT') = Yes Refl 
    decEq LIST LIST | (Just LIST') = Yes Refl 
    decEq (Imp a b) (Imp c d) | (Just Imp') = decEqCong2 (decEq a c) (decEq b d) 
    decEq (Sum a b) (Sum c d) | (Just Sum') = decEqCong2 (decEq a c) (decEq b d) 
    decEq (Ten a b) (Ten c d) | (Just Ten') = decEqCong2 (decEq a c) (decEq b d) 
    decEq a b | Nothing = ?notequal 

