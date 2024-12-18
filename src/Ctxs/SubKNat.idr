module Ctxs.SubKNat 
import Ctxs.SubNat 
import Ctxs.KNat 

public export
data IsSubKNat : {a, b : Nat} -> IsSubNat a b -> KNat a -> KNat b -> Type where
  IdK    :                        IsSubKNat         Id  l      l
  ConsRT : IsSubKNat s    l  m -> IsSubKNat        s  l  (S m)
  ConsRK : IsSubKNat s    l  m -> IsSubKNat        (ConsR s)  l  (K m)
