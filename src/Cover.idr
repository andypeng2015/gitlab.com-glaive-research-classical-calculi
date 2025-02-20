import Data.Vect
import Data.Vect.Quantifiers

Vec' : Type -> Nat -> Type
Vec' a n = Vect n a

namespace PlainCovers
  data Cover0 : List a -> Type where
    Done0 : Cover0 []
    Keep0 : Cover0 as -> Cover0 (a::as)

  data Cover1 : (k, l : List a) -> Type where
    Done1 : Cover1 [] []
    Keep1 : Cover1 as bs -> Cover1 (a::as) (b::bs)

  data Cover2 : (k, l, m : List a) -> Type where
    Done2  :                 Cover2      []       []       []
    KeepL  : Cover2 k l m -> Cover2 (a :: m) (a :: k)       l
    KeepR  : Cover2 k l m -> Cover2 (a :: m)       k  (a :: l)

  data Cover3 : (k, l, m, r : List a) -> Type where
    Done3  :                    Cover3      []       []       []   []
    KeepL3  : Cover3 k l m r -> Cover3 (a :: m) (a :: k)       l  r
    KeepR3  : Cover3 k l m r -> Cover3 (a :: m)       k  (a :: l) r
    KeepM3  : Cover3 k l m r -> Cover3 (a :: m)       k        l  (a::r)


namespace AllCovers
  data Cover1 : (l : List a) -> All {n=1} List as -> Type where
    Done1 : Cover1 [] [[]]
    Keep1 : Cover1 as [bs] -> Cover1 (a::as) [b::bs]

  data Cover2 : (l : List a) -> All {n=2} List as -> Type where
    Done2  :                      Cover2      []       [[], []]
    KeepL  : Cover2 l [as, bs] -> Cover2 (a :: l) [a :: as,  bs]
    KeepR  : Cover2 l [as, bs] -> Cover2 (a :: l) [as , a :: bs]



  data Cover3 : (l : List a) -> All {n=3} (Vec' a) ns -> Type where
    Done3   :                          Cover3       [] [[], [], []]
    Keep13  : Cover3 l [as, bs, cs] -> Cover3 (a :: l) [a :: as,  bs, cs]
    Keep23  : Cover3 l [as, bs, cs] -> Cover3 (a :: l) [as , a :: bs, cs]
    Keep33  : Cover3 l [as, bs, cs] -> Cover3 (a :: l) [as , bs,   a::cs]

--namespace Const
--  data Alls : (n : Nat) -> (a : Type) -> All {n} List ns -> Type where
--    Nil : Alls 0 a []
--    ConsNil : Alls n a ns -> Alls n a ([]::ns)
--    Cons : a -> Fin n -> Alls n a ns -> Alls

--  data Cover3 : (k, l, m, r : List a) -> Type where
--    Done3  :                    Cover3      []       []       []   []
--    KeepL3  : Cover3 k l m r -> Cover3 (a :: m) (a :: k)       l  r
--    KeepR3  : Cover3 k l m r -> Cover3 (a :: m)       k  (a :: l) r
--    KeepM3  : Cover3 k l m r -> Cover3 (a :: m)       k        l  (a::r)
