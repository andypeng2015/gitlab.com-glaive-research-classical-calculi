module Polymorphic.CBV.Reduction

import Ctxs.KNat
import Ctxs.KFin
import Polymorphic.CBV.Ty
import Ctxs.Run 
import Polymorphic.CBV.Term 
import Polymorphic.CBV.Renaming
import Polymorphic.CBV.Substitution

public export
reduce : {a, b : Nat} -> {g : KNat a} -> {d : KNat b} -> Cmd a g b d -> Run2 (Cmd a g b d) (Value a g b d)
reduce (Let t a c)                       = Ok2 $ subst1 c a  
reduce (C (Mu a c) e)                    = Ok2 $ cosubst1 c e  
reduce (C (Val (FixV t c)) co)           = Ok2 $ bisubst c (FixV t c) co 
reduce (C (Val v) (Mut x c))             = Ok2 $ subst1 c v 
reduce (C (Val (In x)) (Out f c))        = Ok2 $ subst1 c x
reduce (C (Val (Pack a v)) (Unpack f c)) = Ok2 $ subCmdTy1 c a v 
reduce (C (Val (Lam a b c)) (AppC t e))  = Ok2 $ bisubst c t e 
reduce (C (Val (Inl x)) (MatS _ _ l _))  = Ok2 $ subst1 l x
reduce (C (Val (Inr x)) (MatS _ _ _ r))  = Ok2 $ subst1 r x
reduce (C (Val (Pair t u)) (MatP _ _ c)) = Ok2 $ subst2 c t u 
reduce (C (Val v) (CoVar FZ)) = Done v
reduce _ = Stop2

partial public export
run :  {a, b : Nat} -> {g : KNat a} -> {d : KNat b} -> Cmd a g b d -> Either (Cmd a g b d) (Value a g b d) 
run x = iter3 reduce x
