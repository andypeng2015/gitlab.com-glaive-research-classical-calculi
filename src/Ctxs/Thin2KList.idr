module Ctxs.Thin2KList 

import Ctxs.Thin 
import Ctxs.Ctx1 

public export
data Thin2 : Ctx1 as -> Thin as bs -> Ctx1 bs -> Type where 
  Stop   : Thin2 [] Stop []
  DropT  : Thin2 m th n -> Thin2 (a :: m)       th    n
  DropK  : Thin2 m th n -> Thin2 (a ::: m) (Drop th)   n

  KeepT : Thin2 m th n -> Thin2 (a :: m) th (a :: n)
  KeepK : Thin2 m th n -> Thin2 (a ::: m) (Keep th) (a ::: n)

public export
Op : (Ctx1 as -> Thin as bs -> Ctx1 bs -> Type) -> Ctx1 bs -> Op Thin bs as -> Ctx1 as  -> Type 
Op p l th r = p r th l 

