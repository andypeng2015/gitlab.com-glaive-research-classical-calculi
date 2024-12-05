module Polymorphic.CBV.Relevant.Cover2

import Ctxs.KNat

public export
data Cover2 : (g : KNat m) -> (d : KNat n) -> (f : KNat l) -> Type where
  Done2   :                Cover2      Z       Z       Z
  Left2   : Cover2 k l m -> Cover2 (S k)       l  (S m)
  Right2  : Cover2 k l m -> Cover2       k  (S l) (S m)
  Both2   : Cover2 k l m -> Cover2 (S k) (S l) (S m)
