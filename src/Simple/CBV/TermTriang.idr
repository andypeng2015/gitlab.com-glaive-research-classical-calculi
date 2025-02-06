module Simple.CBV.TermTriang

import Simple.CBV.Ty

import Data.List.Elem
import Ctxs.SubList

-- Trying to apply the lesson from Triangular to define independent contexts

data Triangular : (Ctx, Ctx) -> Type where
  NilT : Triangular ([], [])
  ConsL : (a : Ty) -> Triangular (as, bs) -> Triangular (a :: as, bs)
  ConsR : (b : Ty) -> Triangular (as, bs) -> Triangular (as, b::bs)

mutual
  data Cmd1 : Triangular (g, d) -> Type where
    C1 : Term1 {g, d} tr a -> CoTerm1 {g, d} tr a -> Cmd1 tr

  data Term1 : Triangular (g, d) -> Ty -> Type where
    Mu1    : Cmd1 (ConsR a tr) -> Term1 tr a
    Val1 : Value1 tr a -> Term1 tr a

  data Value1 : Triangular (g, d) -> Ty -> Type where

    Inl1 : Value1 tr x -> Value1 tr (Sum x y)

  data CoTerm1 : Triangular (g, d) -> Ty -> Type where
    Mut1   : Cmd1 (ConsL a tr) -> CoTerm1 tr a
--    CoVar : Elem a d -> CoTerm g a d

outl1 : {a, b : Ty} -> CoTerm1 tr (Sum a b) -> CoTerm1 tr a
outl1 e = Mut1 $ C1 (Val1 $ Inl1 $ ?var) (?sh e)
