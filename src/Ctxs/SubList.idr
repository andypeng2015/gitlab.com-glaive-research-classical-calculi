module Ctxs.SubList

%default total
public export
data IsSubList : List a -> List a -> Type where
  Id    :                        IsSubList           l      l
  ConsR : IsSubList     l  m  -> IsSubList           l  (a::m)
