import IsoRecursive.CBV.Term

import IsoRecursive.CBV.Ty
import IsoRecursive.CBV.Ctx
import Data.Fin 
import Ctxs.Run 
import Data.List.Elem 
import Ctxs.Thin 

import Ctxs.SubList
import Data.Fin 
{-
lam : {n : Nat} -> {a, b : Ty n} -> Term (E a::g) b d -> Term g (Imp a b) d
lam t =
  Val $ Lam $ C {prf = ConsR Id, prf1 = Id} t (CoVar Here)

merge : {n : Nat} -> {a, b, c : Ty n} -> Cmd [E a] [E c] -> Cmd [E b] [E c] -> Cmd [E (Sum a b)] [E c]
merge l r = C {prf = Id, prf1 = ConsR Id} (Val $ Var Here) (MatS l r)

NAT : Ty 0
NAT = Fix (Sum One (TVar FZ))

natCaseTrue : Cmd [E NAT] [E $ Sum One NAT]
natCaseTrue = C {prf=Id, prf1=Id} (Val $ Inr $ Var Here) (CoVar Here)

--natElim : {a : Ty 0} -> Cmd [] [E a] -> Cmd [E $ Ten a NAT] [E a] -> Cmd [E NAT] [E a]
--natElim acc plus = let t = Mu natCaseTrue in  
-- Fix 
--    (C 
--      (shiftTerm t) 
--      (MatS
--        (shiftCmd acc)
--        (shiftCmd $ Let {g=[a, NAT]} {d=[a]} {b=(Ten a NAT)} 
--          (shiftCmd $ 
--            (C {g=[a, NAT]} {d=[Ten a NAT]} (Val $ Pair (Var $ Here) (Var $ There Here)) (CoVar Here)))
--          (shiftCmd plus))))
--
{-}
-- Types
BOOL : Ty 0
BOOL = Sum One One 

Maybe : Ty n -> Ty n 
Maybe a = Sum One a 

Nothing : {a : Ty n} ->  Term g (Maybe a) d  
Nothing = Val $ Inl Triv 

-- TODO: remove annotations for `n` everywhere

natZero : Value g NAT d 
natZero = In $ Inl Triv

natSucc : Value g NAT d -> Value g NAT d 
natSucc v = In $ Inr v

zero : Value 
zero = In $ Inl Triv 

succ : Value -> Value 
succ v = In $ Inr v

-- four : Nat
four : Value 
four =  succ $ succ $ succ $ succ zero 

fourplus : Value 
fourplus =  succ $ succ $ succ $ succ "x" 

typefour = check [] [] 0 NAT four 

typeplusfour = check [("x", E NAT)] [] 0 NAT fourplus

id : Cmd 
id = C "i" "o"

--typeid = checkCmd [("i", E BOOL)] [("o", E BOOL)] id

--Just : {a : Ty n} -> {g, d : Ctx} -> Value g a d -> Term g (Maybe a) d  
--Just t = Val $ Inr t 

--id' : Cmd 
--id' = C (Val $ Var 0 ("i", BOOL)) (CoVar 0 ("o", BOOL))

--empty : CoTerm 
--empty = Empty 0 One 

test1 : Cmd 
test1 = C (Val Triv) empty

---- prjl: Cmd [Ten a b] [a]
--prjl : Cmd 
--prjl = C (Val $ Var 0 ("a", Ten BOOL One))
--  (MatP 0 ("l", BOOL) ("r", One) $ C (Val $ Var 0 ("l", BOOL)) (CoVar 0 ("o", BOOL)))  
--
--cprjl = check [("a", E {n=0} (Ten BOOL One))] [("o", E {n=0} BOOL)] prjl 

-- [Ten (Sum One One) NAT] [Sum One One]

--check [("i", E BOOL)] [("o", E BOOL)] id'
-- TODO: Redo with the surface syntax 

{-}

Comp : {a, b, c : Ty n} -> Cmd [a] [b] -> Cmd [b] [c] -> Cmd [a] [c]
Comp c1 c2 = 
  Let 
    (shiftCmd {is2 = Cons2 $ ConsR Id} c1) 
    (shiftCmd {is1 = Cons2 $ ConsR Id} c2) 

idCmd : {a : Ty n} -> Cmd [a] [a]
idCmd = C (Val $ Var Here) (CoVar Here)

maybeElim : {a, b : Ty n} -> Cmd [] [b] -> Cmd [a] [b] -> Cmd [Maybe a] [b] 
maybeElim nothing just = 
  (C (Val $ Var Here) 
    (MatS 
      (shiftCmd nothing) 
      (shiftCmd $ Comp just idCmd ))) 


-- Morally correct Fix?

Fix : {a : Ty n} -> Cmd (a::g) (a::d) -> Cmd g (a::d) 
Fix c = C (Val $ FixV (shiftCmd c)) (CoVar Here) 

-- 
natCaseFalse : Cmd [NAT] [Sum One NAT]
natCaseFalse = C (Val $ Inl Triv) (CoVar Here)



--Fix : {a : Ty n} -> Cmd (a::g) (a::d) -> Cmd g (a::d) 
Fix : Cmd -> Cmd 
Fix c = C (Val $ FixV ("c", ?a) c) (CoVar "out")

{-
Prelude> let fact n = if n == 0 then 1 else n * fact (n-1) in fact 5
120
Prelude> fix (\rec n -> if n == 0 then 1 else n * rec (n-1)) 5
120

fix (\rec f l -> if null l then [] else f (head l) : rec f (tail l)) (+1) [1..3]
[2,3,4]
-}


ex1 : Cmd [] [NAT]
ex1 = 
  Let 
    (C (Just $ Succ Zero) (CoVar Here))
    (C (Val $ Var Here) (shiftCoTerm $ Mut $ 
      maybeElim (C (Val $ Zero) (CoVar Here)) idCmd) )

right : Cmd [Ten (Sum One One) NAT] [Sum One One]
right = C (Val $ Var Here) 
  (MatP $ C (Val $ Inr Triv) (CoVar Here))  

ex2 : Cmd [] [BOOL]
ex2 = 
  C (Val $ Succ Zero) (Mut $ 
    natElim (C (Val $ Inl Triv) (CoVar Here)) right) 


-- App can't be implemented without a way to lower a term?
Down : Term g a d -> Value g a d 

app : {a, b : Ty n} -> Term g (Imp a b) d -> Term g a d -> Term g b d
app t u =
  Mu $
    C (shiftTerm t) (AppC (shiftValue $ Down u) (CoVar Here))

ImpL : {a, b : Ty n} -> Cmd (b::g) d -> Cmd g (a::d) ->  Cmd (Imp a b::g)  d
ImpL c1 c2 = 
  C 
    (Val $ Var Here) 
    (AppC (shiftValue $ Down $ Mu $ c2) (shiftCoTerm $ Mut c1)) 

ImpR : {a, b : Ty n} -> Cmd (a::g) (b::d) -> Cmd g (Imp a b :: d)
ImpR c =
  C (shiftTerm $ Val $ Lam c) (CoVar Here)


-- Helper functions 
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
--    (C (Val $ Inl {y = One} Triv) (CoVar Here)) 
--    (C (Val $ Inr {x = NAT} $ Var Here) (CoVar $  Here)))

--sum : Cmd [LIST] [NAT] 
--sum = C 
--  (Val $ Var Here)
--  (CaseList 
--    (C (Val $ Inl {y = NAT} Zero) (CoVar Here)) 
--    (C (Val $ Inr {x = NAT} $ Var Here) (CoVar $  Here)))

--let_ : {g, d : List Ty n} -> {a, b : Ty n} -> Term g a d -> Term (a::g) b d -> Term g b d    
--let_ t u = Mu $ C (shiftTerm t) 
--                  (C (shiftTerm u) (CoVar Here))

--testSwap : let x = stepIter termSwap in x = C (Val (Pair (Succ Zero) Zero)) (CoVar Here)
--testSwap = Refl

--letRec : {g, d : List Ty n} -> {a, b : Ty n} -> Term (a::g) a d -> Term (a::g) b d -> Term g b d
--letRec t u = Mu' $ C (renameTerm ids wk t) 
--              (?muts $ C (renameTerm ids wk u) (CoVar Here))

