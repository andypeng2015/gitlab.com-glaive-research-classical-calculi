module Polymorphic.Polarised.Reduction

import Polymorphic.Polarised.Environment 
import Polymorphic.Polarised.Term 
import Polymorphic.Polarised.Ty
import Ctxs.Run 
import Ctxs.Ctx1

cosubst1P : Cmd as bs g (Set :: d) -> CoTermP as bs g Set d -> Cmd as bs g d

subst1P : Cmd as bs (Set :: g) d -> Value as bs g Set d -> Cmd as bs g d
subst1P inThis this = ?subst1P_rhs

subst2P : Cmd as bs (Set :: (Set :: g)) d -> Value as bs g Set d -> Value as bs g Set d -> Cmd as bs g d

subst1N : Cmd as bs g (Op :: d) -> Stack as bs g Op d -> Cmd as bs g d

cosubst1N : Cmd as bs (Op :: g) d -> TermN as bs g Op d -> Cmd as bs g d

subst2N : Cmd as bs g (Op :: (Op :: d)) -> Stack as bs g Op d -> Stack as bs g Op d -> Cmd as bs g d

subTyTrmP : Cmd (Set :: as) bs (s :: (Set ::: g)) d -> Ty as Set bs -> Value as bs g Set d -> Cmd as bs g d

subTyTrmN : Cmd as (Op :: bs) g (s :: (Op ::: d))   -> Ty as Op bs -> Stack as bs g Op d -> Cmd as bs g d

reduce : Cmd as bs g d -> Run (Cmd as bs g d) --(Value as bs g d)
reduce (C (Mu c) co)                  = Ok $ cosubst1P c co 
reduce (C (Val v) (Mut c))            = Ok $ subst1P c v 
reduce (C (Val (Pair l r)) (MatP c))  = Ok $ subst2P c l r 
reduce (C (Val (Inl v)) (MatS c _))   = Ok $ subst1P c v
reduce (C (Val (Inr v)) (MatS _ c))   = Ok $ subst1P c v
reduce (C (Val (NotNR s)) (MatNegL c)) = Ok $ subst1N c s
reduce (C (Val (DownR t)) (MatDown c)) = Ok $ cosubst1N c t
reduce (C (Val (Pack a v)) (Unpack f c)) = Ok $ subTyTrmP c a v
reduce (COp s (MuN c))                   = Ok $ cosubst1N c s
reduce (COp (MutN c) (CoVal s))          = Ok $ subst1N c s
reduce (COp (MatR c _) (CoVal (Fst s)))      = Ok $ subst1N c s
reduce (COp (MatR _ c) (CoVal (Snd s)))      = Ok $ subst1N c s
reduce (COp (MatPar c) (CoVal (Para l r)))   = Ok $ subst2N c l r
reduce (COp (MatNegR c) (CoVal (NotPL s)))   = Ok $ subst1P c s
reduce (COp (MatUp c) (CoVal (UpL s)))       = Ok $ cosubst1P c s
reduce (COp (RTLam c) (CoVal (TLam a s)))    = Ok $ subTyTrmN c a s
reduce _ = Stop

