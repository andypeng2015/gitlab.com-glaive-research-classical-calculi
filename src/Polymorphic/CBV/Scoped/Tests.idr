module Polymorphic.CBV.Scoped.Tests

import Polymorphic.CBV.Scoped.ExamplesRaw
import Polymorphic.CBV.Scoped.Run
import Polymorphic.CBV.Scoped.Raw as Raw
import Polymorphic.CBV.Scoped.ToDeBruijn
import Polymorphic.CBV.Scoped.Ty
import Polymorphic.CBV.Scoped.Named 
import Polymorphic.CBV.Scoped.Term as Core
import Ctxs.KNat
import Ctxs.KFin

record Test where 
  constructor T 
  ctxg : KList {b=Name} Name []
  ctxd : KList {b=Name} Name []
  cmd : Cmd
--  expected : Result 

testStep : Test -> Result
testStep (T ctxg ctxd cmd ) = step cmd [] [] ctxg ctxd

test : Test -> Result
test (T ctxg ctxd cmd ) = go cmd ctxg ctxd

-- o : (One, Bool) = Pair Triv (Inl Triv)
swap : Test 
swap = 
  T [] ["o"] 
    (Let "x" (Ten BOOL One) (Pair (Inl Triv) Triv) swap)

-- o : Bool = True 
id : Test 
id = T [] ["o"] 
  (Let "x" BOOL True id)

-- o : Bool = False = Inr Triv
notTrue : Test 
notTrue = T [] ["o"] 
  (Let "i" BOOL True not)

-- o : Bool = False = Inl Triv
notFalse : Test 
notFalse = T [] ["o"] 
  (Let "i" BOOL False not)

-- o : Bool = True = Inr Triv
fst : Test 
fst = T [] ["o"] $ 
  Let "i" (Ten BOOL One) (Pair True Triv) fst

-- o : One = Triv
snd : Test 
snd = T [] ["o"] $ 
  Let "i" (Ten BOOL One) (Pair True Triv) snd

-- (rem : NAT), (l : LIST) |- o : NAT, rem : NAT
lengthF : Test 
lengthF = T ["rem", "l"] ["o", "rem"] $
  Let "rem" NAT natZ $ (Let "l" (LIST BOOL) (cons True nil)) lengthF

lengthF' : Test 
lengthF' = T ["l"] ["o"] $
  C (Val $ FixV "rem" NAT $ (Let "l" (LIST BOOL) nil) lengthF) "o"

plusZeroThree : Test
plusZeroThree = T [] ["o"] $
  Let "ab" (Ten NAT NAT) (Pair natZ nat3) plus 

--runTest' : Test -> IO () 
--runTest' (T ctxg ctxd cmd) = case go cmd ctxg ctxd of
--  Ok c => ?xls 
--  Fail err => print err   
