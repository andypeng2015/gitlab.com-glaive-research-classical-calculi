import Data.List.Elem
import Ctxs.MaybeQuantifiers
import Data.List.Quantifiers

data Map1 : (q : {0 x : a} -> p x -> Type) -> All p ns
        -> All (AllM p) ms -> Type where
  Nil : {0 q : {0 x : a} -> p x -> Type} -> Map1 {p} q [] []
  Cons : {0 q : {0 x : a} -> p x -> Type}
    -- what goes here
    -> Map1 {ns, p} q as bs
    -> Map1 {ns=n::ns} {p} q (s::as) (el::bs)

--  Cons : (s : a) -> (el : Maybe b) -> Map1 a b as bs -> Map1 a b (s::as) (el::bs)

{-
public export
data Elem2 : a -> b -> Map a b ns bs -> Type where
  Here2 : Elem2 x y (Cons x (Just y) ms)
  There2 : Elem2 x y ms -> Elem2 x y (Cons z w ms)
