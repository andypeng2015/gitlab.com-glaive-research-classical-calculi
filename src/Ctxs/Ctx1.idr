module Ctxs.Ctx1 

import Ctxs.SubList
%hide Data.List1.infixr.(:::)

export infixr 8 :::
public export
data Ctx1 : a -> List b -> Type where 
  Nil : Ctx1 a []
  (::) : a -> Ctx1 a g -> Ctx1 a g 
  (:::) : (k : a) -> Ctx1 a g -> Ctx1 a (k :: g)

public export
data Elem1 : a -> Ctx1 a ks -> Type where 
  Here   : Elem1 a (a::ks)
  There  : Elem1 a ks -> Elem1 a (k::ks)
  ThereK : Elem1 a ks -> Elem1 a (k:::ks)

public export
data IsSubCtx1 : {as, bs : List a} -> IsSubList as bs -> Ctx1 a as -> Ctx1 a bs -> Type where 
  Id    :                        IsSubCtx1         Id  l             l
  Cons  : IsSubCtx1 s    l  m -> IsSubCtx1        s  l          (a:: m)
  ConsK : IsSubCtx1 s    l  m -> IsSubCtx1        (ConsR s)  l  (a ::: m)

public export
actsK : IsSubCtx1 sub dl d -> Elem1 a dl -> Elem1 a d
actsK Id el = el 
actsK (Cons x) el = There $ actsK x el 
actsK (ConsK x) el = ThereK $ actsK x el 
