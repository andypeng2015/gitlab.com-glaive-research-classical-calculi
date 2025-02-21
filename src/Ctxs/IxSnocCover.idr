module Ctxs.IxSnocCover

import Ctxs.SnocCover
import Data.List.Elem
import Decidable.Equality
import Data.SnocList.Quantifiers

public export
data IxCover : {k, l, m : SnocList a} -> {0 p : a -> Type}
  -> All p k -> All p l -> All p m -> Type where
  Done   :                IxCover      [<]       [<]       [<]
  Left   : IxCover {p} k l m -> IxCover (k :< a)       l  (m :< a)
  Right  : IxCover {p} k l m -> IxCover       k  (l :< a) (m :< a)
  Both   : IxCover {p} k l m -> IxCover (k :< a) (l :< a) (m :< a)
