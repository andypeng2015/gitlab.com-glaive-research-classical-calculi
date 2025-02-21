module Simple.CBV.Reduction

import Simple.CBV.Ty
import Simple.CBV.Term
import Simple.CBV.Renaming
import Simple.CBV.Substitution
import Ctxs.Thin
import Ctxs.Run

import Data.List.Elem

subst1x : {g, d : Ctx} -> {a : Ty}
      -> Cmd (a :: g) d -> Value (a :: g) a d -> Cmd g d
subst1x inThis this = subst (ConsV ?axs ?bxs) idCoSub inThis
--subst1 c v = subst (ConsV idSub v) idCoSub c

subst1' : Value (a :: g) b d -> Value g a d -> Value g b d

public export
reduce : {g, d : Ctx} -> Cmd g d -> Run (Cmd g d)
reduce (Let v c) = Ok $ subst1 c v
reduce (Comb2 v cm m) = Ok $ biSubst cm v m
reduce (Comb3 v cm1 cm2 m) = Ok $ biSubst cm1 v (Mut $ cosubst1 cm2 (wkLCo m))
reduce (LetRec v c) = ?hmm --Ok $ subst1 c (FixV v)
reduce (C (Mu   c)       e )           = Ok $ cosubst1 c e
reduce (C (Val  v) (Mut  c))           = Ok $ subst1 c v
reduce (C (Val (FixV c)) co) = Ok $ biSubst c (FixV c) co
--reduce (C (Val (FixV c)) co)
--  = let v' = subst1' c (FixV c) in
--    Ok $ C (Val v') co
--  Ok $ cosubst1 (subst1 c (wkVR (FixV c))) co
reduce (C (Val (Pair t u)) (MatP c))   = Ok $ subst1 (subst1 c (wkL t)) u
reduce (C (Val (Inl v)) (MatS l _))    = Ok $ subst1 l v
reduce (C (Val (Inr v)) (MatS _ r))    = Ok $ subst1 r v
reduce (C (Val (Lam c)) (AppC t e))    = Ok $ biSubst c t e
reduce (C (Val v) Empty) = Stop
reduce (C (Val Nil) (CaseList acc _)) = Ok $ acc
reduce (C (Val (Cons x y)) (CaseList _ mult)) = Ok $ subst2 mult x y
reduce _ = Stop

public export
stepIter : {g, d : List Ty} -> Cmd g d -> Cmd g d
stepIter = iter reduce
