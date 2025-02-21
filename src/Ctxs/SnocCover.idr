module Ctxs.SnocCover

import Data.List.Elem
import Decidable.Equality

public export
-- TODO: Make the total on the left
data Cover : (k, l, m : SnocList a) -> Type where
  Done   :                Cover      [<]       [<]       [<]
  Left   : Cover k l m -> Cover (k :< a)       l  (m :< a)
  Right  : Cover k l m -> Cover       k  (l :< a) (m :< a)
  Both   : Cover k l m -> Cover (k :< a) (l :< a) (m :< a)

public export
cartesian : {as : SnocList a} -> Cover as as as
cartesian {as = [<]} = Done
cartesian {as = (xs :< x)} = Both $ cartesian {as=xs}

public export
idRight : {xs : SnocList a} -> Cover [<] xs xs
idRight {xs=[<]} = Done
idRight {xs=(xs :< x)} = Right $ idRight


public export
prjl : Cover k [<] m -> k = m
prjl Done = Refl
prjl (Left x) = ?prjl_rhs_1
