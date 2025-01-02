module Ctxs.Relevant 

import Data.List.Elem 
import Decidable.Equality


public export
data Cover : (k, l, m : List a) -> Type where
  Done   :                Cover      []       []       []
  Left   : Cover k l m -> Cover (a :: k)       l  (a :: m)
  Right  : Cover k l m -> Cover       k  (a :: l) (a :: m)
  Both   : Cover k l m -> Cover (a :: k) (a::xs)  (a :: m)

public export
idL : {g : List a} -> Cover g [] g
idL {g = []} = Done 
idL {g = (x :: xs)} = Left $ idL {g = xs} 

public export
idR : {g : List a} -> Cover [] g g
idR {g = []} = Done 
idR {g = (x :: xs)} = Right $ idR {g = xs} 

public export
remove : (Eq a) => a -> List a -> List a
remove x [] = []
remove x (y :: ys) = if x == y then ys else x :: remove x ys

public export
union : (Eq a) => List a -> List a -> List a
union [] ys = ys
union (x :: xs) ys = if elem x ys then x :: union xs (remove x ys) else x :: union xs ys
