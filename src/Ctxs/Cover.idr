module Ctxs.Cover

import Data.List.Elem
import Decidable.Equality

public export
-- TODO: Make the total on the left
data Cover : (k, l, m : List a) -> Type where
  Done   :                Cover      []       []       []
  Left   : Cover k l m -> Cover (a :: k)       l  (a :: m)
  Right  : Cover k l m -> Cover       k  (a :: l) (a :: m)
  Both   : Cover k l m -> Cover (a :: k) (a::l)   (a :: m)

cov1 : Cover [0] [0] [0, 0]
cov1 = Left $ Right Done

public export
cartesian : {as : List a} -> Cover as as as
cartesian {as = []} = Done
cartesian {as = (x :: xs)} = Both $ cartesian {as=xs}

public export
idRight : {xs : List a} -> Cover [] xs xs
idRight {xs=[]} = Done
idRight {xs=(x :: xs)} = Right $ idRight


public export
prjl : Cover k [] m -> k = m
prjl Done = Refl
prjl (Left x) = ?prjl_rhs_1
