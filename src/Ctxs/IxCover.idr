module Ctxs.IxCover

import Ctxs.Cover
import Data.List.Elem
import Decidable.Equality
import Data.List.Quantifiers

public export
data IxCover : {k, l, m : List a} -> {0 p : a -> Type}
  -> Cover k l m -> All p k -> All p l -> All p m -> Type where
  Done   :                IxCover cov         []       []       []
  Left   : IxCover {p} cov k l m -> IxCover (Left cov) (a :: k)       l  (a :: m)
  Right  : IxCover {p} cov k l m -> IxCover (Right cov)       k  (a :: l) (a :: m)
  Both   : IxCover {p} cov k l m -> IxCover (Both cov) (a :: k) (a::l)   (a :: m)
