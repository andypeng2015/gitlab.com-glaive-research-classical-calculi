module Polymorphic.Polarised.Environment 

import Polymorphic.Polarised.Ty
import Polymorphic.Polarised.Term 
import Ctxs.Ctx1

data Env2 : (ls : Ctx) -> Ctx1 ls -> Env ls rs xs 
        -> (rs : Ctx) -> Ctx1 rs -> (xs : Ctx) -> Ctx1 xs -> Type where 
  NilV2  : Env2 a g NilV [] [] b d 
  ConsV2 : Value a b g k d -> Env2 a g env ity itrm b d -> Env2 a g env ity (k :: itrm) b d   
  ConsVK : (t : Ty a k b) -> Env2 a g env ity itrm b d  
    -> Env2 a g (ConsV t env) (k :: ity) (k ::: itrm) b d

--data BiEnv2 : (a', a, b, b' : Ctx) -> BiEnv a' a b b' -> KNat a' -> KNat a -> KNat b -> KNat b' -> Type where 
--  InEnv2 : {al : Nat} -> {gl : KNat al} -> {dr : KNat br} -> {0 coenv : CoEnv al b b'} 
