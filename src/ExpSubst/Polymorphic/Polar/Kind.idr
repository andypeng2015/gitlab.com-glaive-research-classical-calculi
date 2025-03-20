module ExpSubst.Polymorphic.Polar.Kind
import Decidable.Equality

public export
Name : Type
Name = String

public export
data Kind : Type where
  Set : Kind
  Op : Kind
--  Prod : Kind -> Kind -> Kind

public export
data Dual : Kind -> Kind -> Type where
  L : Dual Set Op
  R : Dual Op Set

public export
dual : (k : Kind) -> (op ** Dual op k)
dual Set = (Op ** R)
dual Op = (Set ** L)

public export
Show Kind where
  showPrec d Set = "Set"
  showPrec d Op = "Op"
--  showPrec d Top = "Top"

public export
Uninhabited (Set = Op) where
  uninhabited Refl impossible

public export
Uninhabited (Op = Set) where
  uninhabited Refl impossible

public export
DecEq Kind where
 decEq Set Set = Yes Refl
 decEq Set Op = No absurd
 decEq Op Set = No absurd
 decEq Op Op = Yes Refl

public export
Eq Kind where
  Set == Set = True
  Op == Op = True
  _ == _ = False
