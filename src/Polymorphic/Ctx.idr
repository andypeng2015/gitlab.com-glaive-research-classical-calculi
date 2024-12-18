module Polymorphic.Ctx

import Polymorphic.Ty 
import Ctxs.Thin 

%default total 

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

  SK'   : Elem ks xs el    -> Elem (a :: ks) (a ::: xs) (?k el) 

-- Version that uses existential types to hide the inner context
{-}
data Ex : Type where 
  E : Ty g k -> Ex 

data Ctx' : List Kind -> Type where 
  Nil'   : Ctx' []
  Cons  : Ex -> Ctx' g -> Ctx' g 
  ConsK : (k : Kind) -> Ctx' g -> Ctx' (k :: g)

data Elem' : (ks : List Kind) -> Ctx' ks -> Ex -> Type where 
  Here'  :                      Elem' ks (Cons x xs) x
  There' : Elem' ks xs x     -> Elem' ks (Cons y xs) x
  SK'    : Elem' ks xs el    -> Elem' (a :: ks) (ConsK a xs) el 
