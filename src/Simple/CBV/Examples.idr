import Simple.CBV.Term
import Simple.CBV.Shift
import Data.List.Elem
import Ctxs.Subset

-- Types
BOOL : Ty 
BOOL = Sum One One 

Maybe : Ty -> Ty 
Maybe a = Sum One a 

Nothing : {a : Ty} ->  Term g (Maybe a) d  
Nothing = Val $ Inl Init 

Just : {a : Ty} -> Value g a d -> Term g (Maybe a) d  
Just t = Val $ Inr t 

natCase : Cmd [NAT] [Sum One NAT]

merge : {a, b, c : Ty} -> Cmd [a] [c] -> Cmd [b] [c] -> Cmd [Sum a b] [c]
merge l r = C (Val $ Var Here) (shiftCoTerm $ (MatS l r))

Comp : {a, b, c : Ty} -> Cmd [a] [b] -> Cmd [b] [c] -> Cmd [a] [c]
Comp c1 c2 = 
  Let 
    (shiftCmd {is2 = Cons2 $ ConsR Id} c1) 
    (shiftCmd {is1 = Cons2 $ ConsR Id} c2) 

idCmd : {a : Ty} -> Cmd [a] [a]
idCmd = C (Val $ Var Here) (CoVar Here)

maybeElim : {a, b : Ty} -> Cmd [] [b] -> Cmd [a] [b] -> Cmd [Maybe a] [b] 
maybeElim nothing just = 
  (C (Val $ Var Here) 
    (MatS 
      (shiftCmd nothing) 
      (shiftCmd $ Comp just idCmd ))) 

-- Morally correct Fix?

Fix : {a : Ty} -> Cmd (a::g) (a::d) -> Cmd g (a::d) 
Fix c = C (Val $ FixV (shiftCmd c)) (CoVar Here) 

-- 
natElim :  {a : Ty} -> Cmd [] [a] -> Cmd [(Ten a NAT)] [a] -> Cmd [NAT] [a]
natElim acc plus = let t = Mu natCase in  
 Fix
    (C 
      (shiftTerm t) 
      (MatS 
        (shiftCmd acc)
        (shiftCmd $ Let {g=[a, NAT]} {d=[a]} {b=(Ten a NAT)} 
          (shiftCmd $ 
            (C {g=[a, NAT]} {d=[Ten a NAT]} (Val $ Pair (Var $ Here) (Var $ There Here)) (CoVar Here)))  
          (shiftCmd plus))))


lam : {a, b : Ty} -> Term (a::g) b d -> Term g (Imp a b) d
lam t =
  Val $ Lam $ C (shiftTerm t) (CoVar Here)

-- App can't be implemented without a way to lower a term?
Down : Term g a d -> Value g a d 

app : {a, b : Ty} -> Term g (Imp a b) d -> Term g a d -> Term g b d
app t u =
  Mu $
    C (shiftTerm t) (AppC (shiftValue $ Down u) (CoVar Here))

ImpL : {a, b : Ty} -> Cmd (b::g) d -> Cmd g (a::d) ->  Cmd (Imp a b::g)  d
ImpL c1 c2 = 
  C 
    (Val $ Var Here) 
    (AppC (shiftValue $ Down $ Mu $ c2) (shiftCoTerm $ Mut c1)) 

ImpR : {a, b : Ty} -> Cmd (a::g) (b::d) -> Cmd g (Imp a b :: d)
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

