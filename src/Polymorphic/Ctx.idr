module Polymorphic.Ctx

import Polymorphic.Ty 
import Ctxs.Thin 

public export
data Ctx : List Kind -> Type where 
  Nil   : Ctx []
  (::)  : Ty g k -> Ctx g -> Ctx g 
  (:::) : (k : Kind) -> Ctx g -> Ctx (k :: g)

public export
data Elem : (ks : List Kind) -> Ctx ks -> Ty ks n -> Type where 
  Here  :                     Elem ks (x :: xs) x
  There : Elem ks xs x     -> Elem ks (y :: xs) x
  SK    : Elem ks xs el    -> Elem (a :: ks) (a ::: xs) (Wk el) 

