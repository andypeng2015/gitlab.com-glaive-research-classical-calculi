module Simple.CBN.Shift 

import Data.List.Elem 
import Ctxs.Subset
import Simple.CBN.Term
--import Simple.CBV.Ty

mutual
  public export
  shiftCmd : {auto is1 : IsSubset g g1} -> {auto is2 : IsSubset d d1} -> Cmd g d -> Cmd g1 d1
  shiftCmd (C x y) = C (shiftTerm x) (shiftCoTerm y) 

  public export
  shiftTerm : {auto is1 : IsSubset g g1} -> {auto is2 : IsSubset d d1} -> Term g a d -> Term g1 a d1
  shiftTerm (Var el) = Var $ shift is1 el
  shiftTerm (Mu x) = Mu $ shiftCmd {is2=Cons2 is2} x
  shiftTerm (Lam x) = Lam $ shiftCmd {is1=Cons2 is1, is2=Cons2 is2} x
  shiftTerm (MatR x y) = MatR (shiftCmd {is2 = Cons2 is2} x) (shiftCmd {is2 = Cons2 is2} y)
  shiftTerm (MatPar x) = MatPar $ shiftCmd {is2 = Cons2 $ Cons2 is2} x
  shiftTerm (CApp x y) = CApp (shiftTerm x) (shiftStack y) 
  shiftTerm (CoCaseStr x y) = CoCaseStr (shiftCmd {is2 = Cons2 is2} x) (shiftCmd {is2 = Cons2 is2} y)

  public export
  shiftStack : {auto is1 : IsSubset g g1} -> {auto is2 : IsSubset d d1} -> Stack g a d -> Stack g1 a d1
  shiftStack (CoVar el) = CoVar $ shift is2 el 
  shiftStack Empty = Empty 
  shiftStack (AppC x y) = AppC (shiftTerm x) (shiftStack y) 
  shiftStack (Fst x) = Fst $ shiftStack x 
  shiftStack (Snd x) = Snd $ shiftStack x
  shiftStack (Para x y) = Para (shiftStack x) (shiftStack y)  
  shiftStack (SLam x) = SLam $ shiftCmd {is1=Cons2 is1, is2=Cons2 is2} x 
  shiftStack (Hd x) = Hd $ shiftStack x
  shiftStack (Tail x) = Tail $ shiftStack x

  public export
  shiftCoTerm : {auto is1 : IsSubset g g1} -> {auto is2 : IsSubset d d1} -> CoTerm g a d -> CoTerm g1 a d1
  shiftCoTerm (Mut x) = Mut $ shiftCmd {is1=Cons2 is1} x
  shiftCoTerm (CoVal x) = CoVal $ shiftStack x