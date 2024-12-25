module Ctxs.SubKNat 
import Ctxs.SubNat 
import Ctxs.KNat 
import Ctxs.KFin

public export
data IsSubKNat : {a, b : Nat} -> IsSubNat a b -> KNat a -> KNat b -> Type where
  IdK    :                        IsSubKNat         Id  l      l
  ConsRT : IsSubKNat s    l  m -> IsSubKNat        s  l  (S m)
  ConsRK : IsSubKNat s    l  m -> IsSubKNat        (ConsR s)  l  (K m)

public export
actsK : IsSubKNat sub dl d -> KFin dl -> KFin d
actsK IdK el = el 
actsK (ConsRT x) el = FS $ actsK x el 
actsK (ConsRK x) el = SK $ actsK x el 
