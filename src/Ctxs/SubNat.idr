module Ctxs.SubNat 
import Data.Fin 

public export
data IsSubNat : Nat -> Nat -> Type where
  Id    :                      IsSubNat           l     l
  ConsR : IsSubNat     l  m -> IsSubNat           l  (S m)

public export
acts : IsSubNat dl d -> Fin dl -> Fin d
acts Id el = el 
acts (ConsR x) el = FS $ acts x el 
