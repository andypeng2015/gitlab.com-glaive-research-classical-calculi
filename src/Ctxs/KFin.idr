module Ctxs.KFin 

import Ctxs.KNat 

public export
data KFin : {n : Nat} -> KNat n -> Type where 
  FZ : KFin (S k)
  FS : KFin k -> KFin (S k)
  SK : KFin k -> KFin (K k)
