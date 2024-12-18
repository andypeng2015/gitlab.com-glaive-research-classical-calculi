module Ctxs.Thin2KOp

import Ctxs.ThinNat 
import Ctxs.KNat
import Ctxs.KFin
import Ctxs.SubKNat 
import Ctxs.SubNat 

-- TODO: Derive this as `Op2 Thin2`
public export
data Thin2Op : KNat n -> Op Thin n m -> KNat m -> Type where 
  Done   : Thin2Op Z Done Z
  DropT  : Thin2Op m th n -> Thin2Op m th    (S n)
  DropK  : Thin2Op m th n -> Thin2Op m (Drop th) (K n)

  KeepT : Thin2Op m th n -> Thin2Op (S m) th (S n)
  KeepK : Thin2Op m th n -> Thin2Op (K m) (Keep th) (K n)

public export
renVar : (t : Op Thin n m) -> Thin2Op x t y -> KFin x -> KFin y 
renVar Done Done w = w
renVar t (DropT z) w = FS $ renVar t z w 
renVar (Drop th) (DropK z) w = SK $ renVar th z w
renVar t (KeepT z) FZ = FZ
renVar t (KeepT z) (FS w) = FS $ renVar t z w
renVar (Keep th) (KeepK z) (SK w) = SK $ renVar th z w

public export
idThin2Op : {a : Nat} -> {g : KNat a} -> Thin2Op g ThinNat.idThin g
idThin2Op {g = Z}     = Done 
idThin2Op {g = (S x)} = KeepT $ idThin2Op 
idThin2Op {g = (K x)} = KeepK $ idThin2Op  

public export
wk2Op : {a : Nat} -> {n : KNat a} -> Thin2Op n ThinNat.idThin (S n)
wk2Op = DropT idThin2Op 

public export
wk2Kop : {n : Nat} -> {g : KNat n} -> Thin2Op g (Drop ThinNat.idThin) (K g) 
wk2Kop = DropK idThin2Op 

public export
subToTh2Op : {br : Nat} -> {dr : KNat br} -> {subb : IsSubNat br b} -> IsSubKNat subb dr d' -> Thin2Op dr (subToTh subb) d'
subToTh2Op IdK        = idThin2Op
subToTh2Op (ConsRT x) = DropT $ subToTh2Op x 
subToTh2Op (ConsRK x) = DropK $ subToTh2Op x

