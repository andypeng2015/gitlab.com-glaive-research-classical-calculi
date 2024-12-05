module Ctxs.KNat

public export
data KNat : Nat -> Type where 
  Z : KNat Z
  S : KNat n -> KNat n 
  K : KNat n -> KNat (S n)

public export
forget : KNat n -> Nat 
forget Z = Z
forget (S x) = forget x     -- is ignored
forget (K x) = S $ forget x -- only kind context matters
