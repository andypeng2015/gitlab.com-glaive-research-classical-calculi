module Ctxs.SubList

import Data.List.Elem 
%default total
public export
data IsSubList : List a -> List a -> Type where
  Id    :                        IsSubList           l      l
  ConsR : IsSubList     l  m  -> IsSubList           l  (a::m)

public export
acts : IsSubList dl d -> Elem a dl -> Elem a d
acts Id el = el 
acts (ConsR x) el = There $ acts x el 
