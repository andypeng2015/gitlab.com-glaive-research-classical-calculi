{-

data State : (g', d' : Ctx) -> Type where
  S : Cmd g d -> BiEnv g g' d d' -> State g' d'
  E : Term g a dl -> CoTerm gr a d -> BiEnv g g' d d' -> IsSubList gr g -> IsSubList dl d ->  State g' d'
  V : Value g a d -> CoTerm g' a d' -> BiEnv g g' d d' -> State g' d'

0 step : State x y -> Maybe (State x y)

-- This works???
step (V (Var z) c (Env sg' sd' sub stk )) = Just $ V (sub z) c (func sd')

-- this doesn't
step (V (Inr v) (MatS _ c) (Env sg sd sub stk)) = Just $ S c (Env ?sub1 ?sub2 ?subs (?actss stk))
-- This doesn't too - needs to use subsets
--step (S (C  (Val (Var z)) c) (Env sg sd sub stk)) = 
--  Just $ S (C (Val $ sub z) (?hmmm c)) (Env Id sd Var (CoVar . acts sd))
-- But these subsets dont match, and I dont know why.
step (S (C {sg, sd} (Val (Var z)) c) (Env sg' sd' sub stk)) = Just $ S (C {sg = ?sgs, sd = ?sds} (Val $ (?act sub) z) (c)) (?funcss sd')
-- Covar is broken too
step (S (C (Val v) (CoVar w)) (Env sg sd f g)) = Just $ E (Val v) (g . ?x $ w) ?env ?s1 ?s2 

-- These work
step (S (C {sg, sd} t m) (Env v s f g)) = Just $ E t m (Env v s f g) sg sd -- ok
step (S (C {sg, sd} (Val t) (Mut c)) env) = Just $ S c (?inc t sd env)  -- fine
step (S (C {sg, sd} (Mu c) m) env) = Just $ S c (?incr env) 
--step (S (Let c sub) env)  = Just $ S c (kl sub env)
--step (S (C (Mu c) s) env) = Just $ S c (extr s env)

-- these work but need to be expressed with C'
--step (S (C (Val v) (Mut c)) env) = Just $ S c (extl v env) 
--step (S (C (Val (Pair z w)) (MatP c)) env)  = Just $ S c (extl2 z w env)
--step (S (C (Val (Inl v)) (MatS c _)) env) = Just $ S c (extl v env)
--step (S (C (Val (Inr v)) (MatS _ c)) env) = Just $ S c (extl v env)
--step (S (C (Val (Lam c)) (AppC z w)) env) = Just $ S c (ext2 z w env)

-- Dynamic focusing
--step (S (C (InlT t) c) env) = 
--  Just $ S (C t (Mut (C' {sg = (ConsR Id), sd = Id} (Val $ Inl $ Var Here) c))) env
step _ = Nothing

