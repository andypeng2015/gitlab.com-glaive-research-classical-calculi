module Ctxs.SubNat 

public export
data IsSubNat : Nat -> Nat -> Type where
  Id    :                      IsSubNat           l     l
  ConsR : IsSubNat     l  m -> IsSubNat           l  (S m)
