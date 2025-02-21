module Ctxs.IxCover

import Ctxs.Cover
import Data.List.Elem
import Decidable.Equality
import Data.List.Quantifiers

public export
data IxCover : {k, l, m : List a} -> {0 p : a -> Type}
  -> All p k -> All p l -> All p m -> Type where
  Done   :                IxCover          []       []       []
  Left   : IxCover {p} k l m -> IxCover (a :: k)       l  (a :: m)
  Right  : IxCover {p} k l m -> IxCover       k  (a :: l) (a :: m)
  Both   : IxCover {p} k l m -> IxCover (a :: k) (a::l)   (a :: m)
