import ExpSubst.Polymorphic.CBV.Term as Core
import ExpSubst.Polymorphic.CBV.SOAT as SOAT

import Ctxs.SubList
import Ctxs.Ctx1
import Ctxs.All2
import ExpSubst.Polymorphic.CBV.Raw
import ExpSubst.Polymorphic.CBV.Ty
import ExpSubst.Polymorphic.CBV.Ctx

mutual
  translate :  {ctx2 : Ctx2 k} -> {g : Ctx1 n} -> Cmd ctx2 (g, d) -> All2 (Cmd ctx2) ctx2 -> Cmd g d
  translate (C t m) env = C (transTerm t env) (transMatch m env)
  translate (VarC el) env = translate (indexAll2 el env) env

  transTerm : {ctx2 : Ctx2 k} -> {g : Ctx1 n} -> Term {k} ctx2 g d -> All2 (Cmd ctx2) ctx2 -> Term g d
  transTerm (Val x) env = Val $ transVal x env
  transTerm (Mu sa a c) env = Mu sa a (translate c env)

  transVal : {0 k : HCtx n m} -> {ctx2 : Ctx2 {n, m} k} -> {g : Ctx1 n}
          -> Value {k} g d -> All2 (Cmd {k} ctx2) ctx2 -> Core.Value g d
  transVal (Var x) env = Var x
  transVal Triv _ = Triv

  transMatch :  {ctx2 : Ctx2 k} -> {g : Ctx1 n} -> CoTerm ctx2 g d -> All2 (Cmd ctx2) ctx2 -> CoTerm g d
  transMatch (CoVar x) env = CoVar x
  transMatch (Mut sa a c) env = Mut sa a (translate c env)

shiftCo : CoTerm [] [a] -> CoTerm [a] [a]

shiftCo2 : CoTerm ctx2 [] [a] -> CoTerm ctx2 [a] [a]
shiftCo2 = believe_me

shiftT2 : Term ctx2 g d -> Term ctx2 g (a::d)
shiftT2 = believe_me

-- | Cartesian
idx' : {a : _} -> Cmd ("i"::g) ("o"::d)
idx' = C (Val $ Var Here) (CoVar Here)

--idx'' : {a : _} -> SOAT.Cmd [((a::g), (a::d))] ((a::g), (a::d))
--idx'' = C (Mu a One (VarC Here)) ?m
--(shiftT2 $ Mu a One (VarC Here)) (shiftCo2 $ CoVar Here)

idx2' : Cmd [(["i"], ["o"])] (["i"], ["o"])
idx2' = C (Val $ Var Here) (CoVar Here)

env1 : All2 (Cmd [(["i"], ["o"])]) [(["i"], ["o"])]
env1 = [idx2']

-- | Linear
-- identity function
idx : {a : _} -> Cmd [a] [a]
idx = C (Val $ Var Here) (CoVar Here)

-- trivial use of Mu
public export
id' : SOAT.Cmd [(["i"], ["o"])] (["i"], ["o"])
id' = C (shiftT2 $ Mu "o" One (VarC Here)) (SOAT.CoVar Here)

{-
TODO:
  write id' and id'' in concrete syntax, and test it
  write id' and id'' in a way that uses command variables
  extend parser to parse id' and id''
  test that the result works
  extend it to work with let binders
  write soat for polar
  write bool library?

-}
-- trivial muse of Mu~
id'' : {a : _} -> Cmd [a] [a]
id'' = C (Val $ Var Here) (shiftCo $ Mut a One idx)

-- fstl : {a, b : Ty} -> Term g (Ten a b) d -> Term g a d
-- fstl t = Mu $ C (shiftr t) (MatP $ C (Val $ Var Here) (CoVar Here))
