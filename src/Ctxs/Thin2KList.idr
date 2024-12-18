module Ctxs.Thin2KList 

import Ctxs.Thin 

public export
data Ctx1 : List a -> Type where 
  Nil : Ctx1 []
  (::) : a -> Ctx1 g -> Ctx1 g 
  (:::) : (k : a) -> Ctx1 g -> Ctx1 (k :: g)

data Thin2 : Ctx1 as -> Thin as bs -> Ctx1 bs -> Type where 
  Stop   : Thin2 [] Stop []
  DropT  : Thin2 m th n -> Thin2 (a :: m)       th    n
  DropK  : Thin2 m th n -> Thin2 (a ::: m) (Drop th)   n

  KeepT : Thin2 m th n -> Thin2 (a :: m) th (a :: n)
  KeepK : Thin2 m th n -> Thin2 (a ::: m) (Keep th) (a ::: n)

