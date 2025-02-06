module Ctxs.All2
import Ctxs.Ctx1

import ExpSubst.Polymorphic.Polar.SOAT

data All2 : (0 _ : (a -> Type)) -> Ctx1 a as -> Type where
  Nil : All2 p Nil
  (::) : {0 xs : Ctx1 a as} -> p x -> All2 p xs -> All2 p (x :: xs)
  (:::) : {0 xs : Ctx1 a as} -> p x -> All2 p xs -> All2 p (x ::: xs)

{-
public export
data All2 : (0 _ : (a -> Type)) -> Ctx1 a as -> Type where
  Nil : All2 p Nil
  (::) : {0 xs : Ctx1 a as} -> p x -> All2 p xs -> All2 p (x :: xs)
  (:::) : {0 xs : Ctx1 a as} -> p x -> All2 p xs -> All2 p (x ::: xs)
-- this looks more correct:
--  (:::) : {0 xs : Ctx1 a as} -> (k : p x) -> All2 p xs -> All2 p (k ::: xs)

public export
indexAll2 : Elem1 a ctx2 -> All2 p ctx2 -> p a
indexAll2 Here (x :: _) = x
indexAll2 (There x) (_ :: z) = indexAll2 x z
indexAll2 (ThereK x) (_ ::: z) = indexAll2 x z

public export
NCtxs : (String, List String, List String) -> Type
--NCtxs (n, g, d) = NCtxs' n g d

Ctxs : (List String, List String) -> Type

-- TODO: need to combine All2 and SOAT, so that I can import type declarations too


--data IxElem : {0 z : n} -> {0 x, y : a} -> p (z, x, y) -> {0 xs : List (n, a, a)} -> All p xs -> Type where
--  Z : IxElem {z, x, y} a {xs = (z, x, y) :: xs} (a :: as)
--  S : IxElem {z, x, y} a {xs} bs
--    -> IxElem {z, x, y} a {xs = (z', x', y') :: xs} (b :: bs)

-- data Cmd : All2 NCtxs nms -> Ctxs (n, m) -> Type where

--  VarC : Cmd {n=x, m=y} ctx2 (MkCtxs rec.kind rec.ctxg rec.ctxd)

--  C   : Term ctx2 g k d -> Match ctx2 g k d -> Cmd ctx2 (MkCtxs k g d)
--  VarC : IxElem {p=NCtxs, x, y} rec ctx2 -> Cmd {n=x, m=y} ctx2 (MkCtxs rec.kind rec.ctxg rec.ctxd)

--public export
--data LowerTriangular2 : All2 ?fx nms -> Type where
--  Lin : LowerTriangular2 []
--  (:<) : LowerTriangular2 {nms} as -> {s : String}
--      -> Cmd {n, m} as (MkCtxs k g d)
--      -> LowerTriangular2 {nms = (s, n, m) :: nms}  (MkNCtxs k g d :: as)
