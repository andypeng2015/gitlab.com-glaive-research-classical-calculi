module Ctxs.Thin2K

import Ctxs.ThinNat 
import Ctxs.KNat
import Ctxs.KFin
import Ctxs.SubKNat 
import Ctxs.SubNat 

public export
data Thin2 : KNat n -> Thin n m -> KNat m -> Type where 
  Done   : Thin2 Z Done Z
  DropT  : Thin2 m th n -> Thin2 (S m)       th    n
  DropK  : Thin2 m th n -> Thin2 (K m) (Drop th)   n

  KeepT : Thin2 m th n -> Thin2 (S m) th (S n)
  KeepK : Thin2 m th n -> Thin2 (K m) (Keep th) (K n)

public export
Op : (KNat n -> Thin n m -> KNat m -> Type) -> KNat m -> Op Thin m n -> KNat n -> Type 
Op p l th r = p r th l 

public export
Thin2Op : KNat m -> Op Thin m n -> KNat n -> Type  
Thin2Op = Op Thin2 

public export
renVar : (t : Thin n m) -> Thin2 x t y -> KFin y -> KFin x 
renVar Done Done w = w
renVar t (DropT z) w = FS $ renVar t z w 
renVar (Drop th) (DropK z) w = SK $ renVar th z w
renVar t (KeepT z) FZ = FZ
renVar t (KeepT z) (FS w) = FS $ renVar t z w
renVar (Keep th) (KeepK z) (SK w) = SK $ renVar th z w

public export
idThin2 : {n : _} -> Thin2 n ThinNat.idThin n
idThin2 {n = Z}     = Done 
idThin2 {n = (S x)} = KeepT $ idThin2 
idThin2 {n = (K x)} = KeepK $ idThin2  

public export
wk2 : {n : _} -> Thin2 (S n) ThinNat.idThin n
wk2 = DropT idThin2 

public export
wk2K : {n : Nat} -> {g : KNat n} -> Thin2 (K g) (Drop ThinNat.idThin) g
wk2K = DropK idThin2 

public export
subToTh2 : {al : Nat} -> {gl : KNat al} -> {suba : IsSubNat al a} -> IsSubKNat suba gl g' -> Thin2 g' (subToTh suba) gl
subToTh2 IdK = idThin2
subToTh2 (ConsRT x) = DropT $ subToTh2 x
subToTh2 (ConsRK x) = DropK $ subToTh2 x
