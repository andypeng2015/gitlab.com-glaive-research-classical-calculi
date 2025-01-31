module ExpSubst.Polymorphic.Polar.Ctx

import Data.List.Elem
import ExpSubst.Polymorphic.Polar.Kind
import Ctxs.Ctx1
import Data.List.Quantifiers
import Data.Singleton

import Data.List.Quantifiers

%hide Data.List1.infixr.(:::)

public export
data IxElem : {0 z : n} -> {0 x, y : a} -> p (z, x, y) -> {0 xs : List (n, a, a)} -> All p xs -> Type where
  Z : IxElem {z, x, y} a {xs = (z, x, y) :: xs'} (a :: as)
  S : IxElem {z, x, y} a {xs} bs
    -> IxElem {z, x, y} a {xs = (z', x', y') :: xs} (b :: bs)

--public export
--data All2 : (0 p : (n, a, a) -> Type) -> List (n, a, a) -> Type where
--  Nil2  : All2 p Nil
--  (:::) : {0 xs : List (n, a, a)} -> p (z, x, y) -> All2 p xs -> All2 p ((z, x, y) :: xs)

--public export
--data IxAll : (q : {0 x : a} -> p x -> Type) -> All p xs -> Type where
--  Nil : {0 q : {x : a} -> p x -> Type}
--     -> IxAll {p} {xs = []} q []
--  (::) : {0 q : {x : a} -> p x -> Type}
--      -> q y -> IxAll {p} {xs} q ys -> IxAll {p} {xs = x :: xs} q (y :: ys)

--public export
--data IxAll2 : {0 p : (a, a) -> Type} -> (q : {0 x, y : a} -> p (x, y) -> Type) -> All2 p xs -> Type where
--  Nil : {0 q : {x, y : a} -> p (x, y) -> Type}
--     -> IxAll2 {p} {xs = []} q Nil2
--  (::) : {0 q : {x, y : a} -> p (x, y) -> Type}
--      -> q z -> IxAll2 {p} {xs} q zs -> IxAll2 {p} {xs = (x, y) :: xs} q (z ::: zs)
--

--public export
--data IxElem : {0 x : a} -> p x -> {0 xs : List a} -> All p xs -> Type where
--  Z : IxElem {x = x} a {xs = x :: xs} (a :: as)
--  S : IxElem {x} a {xs} bs
--    -> IxElem {x = x} a {xs = x :: xs} (b :: bs)

--public export total
--ixSelect : {0 q : {0 x : a} -> p x -> Type}
--        -> IxElem y ys -> IxAll {p} {xs} q ys -> q y
--ixSelect Z (y :: ys) = y
--ixSelect (S n) (y :: ys) = ixSelect n ys

--public export total
--ixSelect2 : {0 q : {0 x, y : a} -> {0 z : n} -> p (z, x, y) -> Type}
--        -> IxElem y ys -> IxAll2 {p} {xs} q ys -> q y
--ixSelect2 Z (y :: ys) = y
--ixSelect2 (S n) (y :: ys) = ixSelect2 n ys

public export
Ctx : Type
Ctx = List (Name, Kind)

public export
Map : a -> b -> List (a, b) -> Type
Map a b xs = Elem (a, b) xs

public export
Ctx1 : Ctx -> Type
Ctx1 ctx = Ctx1 (Name, Kind) ctx

public export
curry2 : (a -> b -> c -> d) -> (a, b, c) -> d
curry2 f (a, b, c) = f a b c

public export
record NCtxs' (name : Name) (ctxa : Ctx) (ctxb : Ctx) where
  constructor MkNCtxs
  kind : Kind
  ctxg : Ctx1 (Name, Kind) ctxa
  ctxd : Ctx1 (Name, Kind) ctxb

public export
NCtxs : (Name, Ctx, Ctx) -> Type
NCtxs (n, g, d) = NCtxs' n g d

public export
record Ctxs' (ctxa : Ctx) (ctxb : Ctx) where
  constructor MkCtxs
  kind : Kind
  ctxg : Ctx1 (Name, Kind) ctxa
  ctxd : Ctx1 (Name, Kind) ctxb

public export
Ctxs : (Ctx, Ctx) -> Type
Ctxs (g, d) = Ctxs' g d

public export
Map1 : {ks : List (a, b)} -> a -> b -> Ctx1 (a, b) ks -> Type
Map1 {ks} a b ctx1 = Elem1 {ks} (a, b) ctx1
