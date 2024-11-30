module Ctxs.Map 

import Decidable.Equality 
import Data.List.Elem

-- A partial key-value store
public export
data Map : (a, b : Type) -> List a -> List (Maybe b) -> Type where 
  Nil : Map a b [] [] 
  Cons : (s : a) -> (el : Maybe b) -> Map a b as bs -> Map a b (s::as) (el::bs) 

public export
data Elem2 : a -> b -> Map a b ns bs -> Type where
  Here2 : Elem2 x y (Cons x (Just y) ms)
  There2 : Elem2 x y ms -> Elem2 x y (Cons z w ms)

public export
data UnionList : List (Maybe a) -> List (Maybe a) -> List (Maybe a) -> Type where 
  Done' : UnionList [] [] [] 
  Left' : UnionList l1 l2 l3 -> UnionList (a::l1) (Nothing::l2) (a::l3)
  Right' : UnionList l1 l2 l3 -> UnionList (Nothing::l1) (a::l2) (a::l3)
  Neither' : UnionList l1 l2 l3 -> UnionList (Nothing::l1) (Nothing::l2) (Nothing::l3)
  Both' : UnionList l1 l2 l3 -> UnionList (a::l1) (a::l2) (a::l3)

-- tys3 = join tys tys'
public export
data Union : (ns : List a) -> Map a b ns tys -> Map a b ns tys' -> Map a b ns tys'' -> Type where 
  Done    : Union [] [] [] []
  Left    : Union ns m1 m2 m3 -> Union (s::ns) (Cons s a m1) (Cons s Nothing m2) (Cons s a m3)
  Right   : Union ns m1 m2 m3 -> Union (s::ns) (Cons s Nothing m1) (Cons s a m2) (Cons s a m3)
  Neither : Union ns m1 m2 m3 -> Union (s::ns) (Cons s Nothing m1) (Cons s Nothing m2) (Cons s Nothing m3)
  Both    : Union ns m1 m2 m3 -> Union (s::ns) (Cons s a m1) (Cons s a m2) (Cons s a m3)
  -- merge neither and both? 

public export
decUnion : (DecEq b) => (xs : Map a b as bs) -> (ys : Map a b as bs') 
        -> Maybe (bs'' : List (Maybe b) ** (zs : Map a b as bs'' ** Union as xs ys zs))
decUnion [] [] = Just ([] ** [] ** Done)
decUnion (Cons s Nothing x) (Cons s b w) = do 
  (bs'' ** (zs ** u)) <- decUnion x w 
  pure (b :: bs'' ** Cons s b zs ** Right u)
decUnion (Cons s (Just y) x) (Cons s Nothing w) = do 
  (bs'' ** (zs ** u)) <- decUnion x w 
  pure (Just y :: bs'' ** Cons s (Just y) zs ** Left u)
decUnion (Cons s (Just y) x) (Cons s (Just z) w) with (decEq y z)
  decUnion (Cons s (Just y) x) (Cons s (Just y) w) | (Yes Refl) = do 
    (bs'' ** (zs ** u)) <- decUnion x w 
    pure (Just y :: bs'' ** Cons s (Just y) zs ** Both u)
  decUnion (Cons s (Just y) x) (Cons s (Just z) w) | (No contra) = Nothing  

public export
newMap : {as : List a} -> (bs : List (Maybe b) ** Map a b as bs)
newMap {as = []} = ([] ** Nil) 
newMap {as = (x :: xs)}  = let (as' ** m') = newMap {as=xs} in 
  (Nothing::as' ** Cons x Nothing m')

public export
singleton : {as : List a} -> (s : a) -> b -> Elem s as -> (bs : List (Maybe b) ** Map a b as bs) 
singleton {as = []} s b el = ([] ** Nil)
singleton {as = (x :: xs)} x b Here = let 
  (bs ** m') = newMap {as=xs} in 
    (Just b::bs ** Cons x (Just b) m') 
singleton {as = (x :: xs)} s b (There y) = let 
  (as' ** m') = singleton {as=xs} s b y in 
    (Nothing :: as' ** Cons x Nothing m')

public export
find : {0 el : a} -> Map a b as bs -> Elem el as -> (b ** Elem b bs)
find [] Here impossible
find [] (There x) impossible
find (Cons s x z) Here = (x ** Here)
find (Cons s x z) (There y) = let (b ** prf) = find z y in (b ** There prf)

-- interesting - need to express that bs changes 
--set : DecEq a => {as : List a} -> (s : a) -> Elem s as -> b 
--  -> Map a b as bs -> Maybe (Map a b as bs)  
--set s Here b (Cons s Nothing y) = Just $ Cons s (Just b) y
--set s Here b (Cons s (Just x) y) = ?what_12 
--set s (There x) b (Cons y el z) = ?what_10 
