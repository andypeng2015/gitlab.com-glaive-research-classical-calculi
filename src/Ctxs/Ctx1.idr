module Ctxs.Ctx1 

public export
data Ctx1 : List a -> Type where 
  Nil : Ctx1 []
  (::) : a -> Ctx1 g -> Ctx1 g 
  (:::) : (k : a) -> Ctx1 g -> Ctx1 (k :: g)
