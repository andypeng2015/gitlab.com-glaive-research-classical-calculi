module Ctxs.Triangular

import Data.List1
import Data.List.Quantifiers as List
import Data.List1.Quantifiers as List1

import Ctxs.Ctx1

import ExpSubst.Polymorphic.Polar.Ctx
import ExpSubst.Polymorphic.Polar.Kind
import ExpSubst.Polymorphic.Polar.SOAT

export infixr 5 ::<

public export
data LowerTriangular : List.All.All NCtxs nms -> Type where
  Lin : LowerTriangular []
  (:<) : {k : Kind} -> LowerTriangular {nms} as -> {s : String}
    -> Cmd {n, m} as (MkCtxs k g d)
    -> LowerTriangular {nms = MkBicontext s n m :: nms}  (MkNCtxs k g d :: as)

public export
data LowerTriangular1 : List1.All.All NCtxs nms -> Type where
  (::<) : {k : Kind} -> LowerTriangular {nms} as -> {s : String}
      -> Cmd {n, m} as (MkCtxs k g d)
      -> LowerTriangular1 {nms = MkBicontext s n m ::: nms}  (MkNCtxs k g d ::: as)

public export
Show (LowerTriangular n) where
  showPrec d [<] = ""
  showPrec d (x :< y) = show x ++ " \n " ++ show y

public export
Show (LowerTriangular1 n) where
  showPrec d (x ::< y) = show y ++ "  \n   " ++ show y
