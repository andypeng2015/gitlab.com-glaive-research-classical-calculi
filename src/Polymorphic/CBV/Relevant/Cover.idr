module Polymorphic.CBV.Relevant.Cover 

public export
data Cover : (k, l, m : Nat) -> Type where
  Done   :                Cover      Z       Z       Z
  Left   : Cover k l m -> Cover (S k)       l  (S m)
  Right  : Cover k l m -> Cover       k  (S l) (S m)
  Both : Cover k l m -> Cover (S k) (S l) (S m)

public export
idRight : {g : Nat} -> Cover Z g g 
idRight {g = 0} = Done 
idRight {g = (S k)} = Right idRight 

public export
idLeft : {g : Nat} -> Cover g Z g 
idLeft {g = 0} = Done 
idLeft {g = (S k)} = Left idLeft  

public export
injS : k = m -> S k = S m 
injS Refl = Refl

public export
prjl : Cover Z k m -> k = m
prjl Done = Refl
prjl (Right x) = let p = prjl x in injS p

public export
idRelCov : {n : Nat} -> Cover n n n 
idRelCov {n = 0} = Done 
idRelCov {n = (S k)} = Both idRelCov 

