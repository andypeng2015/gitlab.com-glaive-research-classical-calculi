Ctx : Type
Ctx = List String

data Ctxs : List String -> List (Ctx, Ctx) -> Type where
  Nil1   : Ctxs [] []
  Cons1  : Ty (a, b) -> Ctxs ks ctxs -> Ctxs ks ((a, b)::ctxs)
  ConsK : (k : String) -> Ctxs ks gs -> Ctxs (k :: ks) gs
