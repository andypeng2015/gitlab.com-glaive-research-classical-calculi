module Ctxs.MaybeQuantifiers

public export
data AllM : (0 p : a -> Type) -> Maybe a -> Type where
  Nil : AllM p Nothing
  Some : {x : a} -> {0 p : a -> Type} -> p x -> AllM p (Just x)

public export
data AnyM : (0 p : a -> Type) -> Maybe a -> Type where
  Val : {0 p : a -> Type} -> p x -> AnyM p (Just x)
