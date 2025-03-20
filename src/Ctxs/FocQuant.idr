module Ctxs.FocQuant

import Ctxs.Foc

public export
data AllFoc : (0 p : k -> Type) -> Foc k -> Type where
  No : AllFoc p No
  Yes : {0 p : k -> Type} -> p a -> AllFoc p (Yes a)
