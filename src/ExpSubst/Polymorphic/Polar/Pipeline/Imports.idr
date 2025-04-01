module ExpSubst.Polymorphic.Polar.Pipeline.Imports

import ExpSubst.Polymorphic.Polar.Term as Core
import ExpSubst.Polymorphic.Polar.SOAT as SOAT

import Ctxs.SubList
import Ctxs.Ctx1
import ExpSubst.Polymorphic.Polar.Ty
import ExpSubst.Polymorphic.Polar.Ctx
import ExpSubst.Polymorphic.Polar.Kind
import Data.Singleton
import Data.List1
import ExpSubst.Polymorphic.Polar.Pipeline.StructureCtx
import ExpSubst.Polymorphic.Polar.Pipeline.ScopeCheck

import Data.List.Quantifiers as List
import Data.List1.Quantifiers as List1
import Ctxs.Triangular
%hide Ctxs.Ctx1.infixr.(:::)

data HEnv : List.All.All NCtxs nms -> Type where
  HNil : HEnv []
  (:::) : Cmd {ls, rs} k g d -> {s : String} -> HEnv {nms} gds -> HEnv {nms= MkBicontext s ls rs ::nms} (MkNCtxs k g d :: gds)

lookup : IxElem NCtxs rec hctx -> HEnv hctx -> Core.Cmd rec.kind rec.ctxg rec.ctxd
lookup Z ((:::) cmd env) = cmd
lookup (S x) ((:::) cmd env) = lookup x env

--convn : HEnv hctx -> Cmd hctx' (g, k, d) -> Cmd k g d
mutual
  convCmd : HEnv hctx -> Cmd hctx (MkCtxs k g d) -> Cmd k g d
  convCmd env (C x y) = C (convTerm env x) (convMatch env y)
  convCmd env (Let c (Env2 {env=sub, stk} env2 stk2)) = Let (convCmd env c) (Env2 {env=sub, stk} Id Id (convValue env . env2) (convMatch env . stk2))
  convCmd env (VarC x) = lookup x env

  convTerm : HEnv hctx -> Term hctx k g d -> Term k g d
  convTerm env (Val x)    = Val $ convValue env x
  convTerm env (Mu s a x) = Mu s a $ convCmd env x

  convValue : HEnv hctx -> Value hctx k g d -> Value k g d
  convValue env (Var x) = Var x
  convValue env (Pair x y) = Pair (convValue env x) (convValue env y)
    --Pairs $ (convValue x :: convValue y :: Nil)
  convValue env (Inl x) = Inl $ convValue env x
  convValue env (Inr x) = Inr $ convValue env x
  convValue env Triv = Triv
  convValue env (Neg prf v) = Neg prf $ convValue env v
  convValue env (Down prf v) = Down prf $ convMatch env v
  convValue env (Pack a x) = Pack a (convValue env x)
  convValue env (In x) = In $ convValue env x

  convMatch : HEnv hctx -> Match hctx k g d -> Match k g d
  convMatch env (CoVar x) = CoVar x
  convMatch env (Mut s a x) = Mut s a (convCmd env x)
  convMatch env (MatP sa sb a b x) = MatP sa sb a b (convCmd env x)
  convMatch env (MatS sa sb a b x y) = MatS sa sb a b (convCmd env x) (convCmd env y)
  convMatch env (Unpack sf str f x) = Unpack sf str f (convCmd env x)
  convMatch env (Out sf str f x) = Out sf str f (convCmd env x)
  convMatch env (MatNeg  prf s a x) = MatNeg  prf s a (convCmd env x)
  convMatch env (MatDown prf s a x) = MatDown prf s a (convCmd env x)

public export
convEnv : LowerTriangular hctx -> HEnv hctx
convEnv [<] = HNil
convEnv ((:<) {s} env cmd)  =
  let henv : ?
      henv = convEnv env
  in (:::) (convCmd henv cmd) (convEnv env)

public export
convertTopLevel1 : LowerTriangular1 {nms= xs} structs
  -> Core.Cmd structs.head.kind structs.head.ctxg structs.head.ctxd
convertTopLevel1 (env ::< cmd) = convCmd (convEnv env) cmd


{-
idx2' : Cmd g ([("i", Set)], Set, [("o", Set)])
idx2' = C (Val $ Var Here) (CoVar Here)

idx2'' : Cmd ctx2 ([("o", Set)], Set, [("i", Set)])
idx2'' = C (Val $ Var Here) (CoVar Here)


env1 : IxAll2 {p=Ctxs} (Cmd g) (([("i", Set)], Set, [("o", Set)]) ::: Nil2)
env1 = [idx2']

--[([("i", Set)], Set, [("o", Set)])]) [([("i", Set)], Set, [("o", Set)])]
--([("i", Set)], Set, [("o", Set)])

--env2 : IxAll2 {p=Ctxs} (Cmd g) [ [("i", Set)] Set [("o", Set)], MkP [("o", Set)] Set [("i", Set)]]
--env2 = [idx2', idx2'']

{-
id' : SOAT.Cmd [[("i", Set)] Set [("o", Set)]] ([("i", Set)], Set, [("o", Set)])
id' = C (shiftT2 $ Mu "o" One (VarC Z)) (SOAT.CoVar Here)
