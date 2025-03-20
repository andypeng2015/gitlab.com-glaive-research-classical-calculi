module Ctxs.Foc

public export
data Foc : Type -> Type where
  No : Foc a
  Yes : a -> Foc a
