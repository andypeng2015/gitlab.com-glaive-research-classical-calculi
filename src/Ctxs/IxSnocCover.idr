module Ctxs.IxSnocCover

import Ctxs.SnocCover
import Data.List.Elem
import Decidable.Equality
import Data.SnocList.Quantifiers

public export
data IxCover : {k, l, m : SnocList a} -> {0 p : a -> Type}
  -> Cover k l m -> All p k -> All p l -> All p m -> Type where
  Done   :                IxCover  Done    [<]       [<]       [<]
  Left   : IxCover {p} cov k l m -> IxCover (Left cov) (k :< a)       l  (m :< a)
  Right  : IxCover {p} cov k l m -> IxCover (Right cov)  k  (l :< a) (m :< a)
  Both   : IxCover {p} cov k l m -> IxCover (Both cov) (k :< a) (l :< a) (m :< a)
