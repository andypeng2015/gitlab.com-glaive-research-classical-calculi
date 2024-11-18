import Simple.CBV.Term
import Data.List.Elem

-- Types
BOOL : Ty 
BOOL = Sum One One 

Maybe : Ty -> Ty 
Maybe a = Sum One a 

-- Helper functions 
lam : {g, d : List Ty} -> {a, b : Ty} -> Term (a::g) b d -> Term g (Imp a b) d
lam t = Val $ Lam $ C (renameTerm ids wk t) (CoVar Here)

-- Examples

swapPair : Cmd [Ten NAT BOOL] [Ten BOOL NAT]
swapPair = 
  C 
    (Val $ Var Here) 
    (MatP $ C (Val $ Pair (Var $ There Here) (Var Here)) (CoVar Here))  

swapSum : Cmd [Sum NAT BOOL] [Sum BOOL NAT]
swapSum = 
  C 
    (Val $ Var Here)
    (MatS
      (C (Val $ Inr $ Var Here) (CoVar Here)) 
      (C (Val $ Inl $ Var Here) (CoVar Here)))

-- try making it more generic
ifte : Cmd [BOOL] [NAT]
ifte = 
  C 
    (Val $ Var Here)
    (MatS 
      (C (Val Zero) (CoVar Here))
      (C (Val (Succ Zero)) (CoVar Here)))

--head : Cmd [LIST] [Maybe NAT]
--head = C 
--  (Val $ Var Here)
--  (CaseList 
--    (C (Val $ Inl {y = One} Init) (CoVar Here)) 
--    (C (Val $ Inr {x = NAT} $ Var Here) (CoVar $  Here)))

--sum : Cmd [LIST] [NAT] 
--sum = C 
--  (Val $ Var Here)
--  (CaseList 
--    (C (Val $ Inl {y = NAT} Zero) (CoVar Here)) 
--    (C (Val $ Inr {x = NAT} $ Var Here) (CoVar $  Here)))

let_ : {g, d : List Ty} -> {a, b : Ty} -> Term g a d -> Term (a::g) b d -> Term g b d    
let_ t u = Mu $ C (renameTerm ids wk t) 
                  (?mm $ C (renameTerm ids wk u) (CoVar Here))

--testSwap : let x = stepIter termSwap in x = C (Val (Pair (Succ Zero) Zero)) (CoVar Here)
--testSwap = Refl

--letRec : {g, d : List Ty} -> {a, b : Ty} -> Term (a::g) a d -> Term (a::g) b d -> Term g b d
--letRec t u = Mu' $ C (renameTerm ids wk t) 
--              (?muts $ C (renameTerm ids wk u) (CoVar Here))



-- TODO: functions on Nat to define
-- ¬ 0 
-- < n
-- add
-- odd/even

-- TODO: functions on List
-- length
-- append

-- TODO: functions on streams
-- take n 


--cata : {x : Ty} -> Cmd [Maybe x, p] [x] -> Term [NAT, p] x [] -> Cmd [NAT, p] [x]
-- cata c t = C t (MatS ?xs ?xss) 

--((f a, p) -> a) -> (Mu f, p) -> a
