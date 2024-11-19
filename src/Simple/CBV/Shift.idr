module Simple.CBV.Shift 

import Data.List.Elem 
import Ctxs.Subset
import Simple.CBV.Term
import Simple.CBV.Ty

mutual
  public export
  shiftCmd : {auto is1 : IsSubset g g1} -> {auto is2 : IsSubset d d1} -> Cmd g d -> Cmd g1 d1
  shiftCmd (C t e) = C (shiftTerm t) (shiftCoTerm e)
  shiftCmd {is1} {is2} (Let c1 c2) = 
    Let (shiftCmd {is2=Cons2 is2} c1) (shiftCmd {is1=Cons2 is1} c2)

  public export
  shiftTerm : {auto is1 : IsSubset g g1} -> {auto is2 : IsSubset d d1} -> Term g a d -> Term g1 a d1
  shiftTerm       {is2} (Mu c)       = Mu $ shiftCmd {is2=Cons2 is2} c
  shiftTerm (Val v) = Val $ shiftValue v 

  public export
  shiftValue : {auto is1 : IsSubset g g1} -> {auto is2 : IsSubset d d1} -> Value g a d -> Value g1 a d1
  shiftValue {is1}       (Var el)     = Var $ shift is1 el
  shiftValue             (Pair t u)   = Pair (shiftValue t) (shiftValue u)
  shiftValue              Init        = Init
  shiftValue             (Inl t1)     = Inl $ shiftValue t1
  shiftValue             (Inr t2)     = Inr $ shiftValue t2
  shiftValue Zero = Zero
  shiftValue (Succ v) = Succ $ shiftValue v
  shiftValue Nil = Nil
  shiftValue (Cons v1 v2) = Cons (shiftValue v1) (shiftValue v2)
  shiftValue {is1} {is2} (Lam c)     = Lam $ shiftCmd {is1=Cons2 is1} {is2=Cons2 is2} c
--  shiftValue             (MatR c1 c2) = MatR (shiftCmd c1) (shiftCmd c2)
  shiftValue {is1} {is2} (FixV v) = FixV $ shiftCmd {is1=Cons2 is1} {is2=Cons2 is2} v
  shiftValue (In v) = In $ shiftValue v

  public export
  shiftCoTerm : {auto is1 : IsSubset g g1} -> {auto is2 : IsSubset d d1} -> CoTerm g a d -> CoTerm g1 a d1
  shiftCoTerm       {is2} (CoVar el)   = CoVar $ shift is2 el
  shiftCoTerm {is1}       (Mut c)      = Mut $ shiftCmd {is1=Cons2 is1} c
  shiftCoTerm             (MatP c)     = MatP $ shiftCmd c
  shiftCoTerm              Empty       = Empty
  shiftCoTerm             (MatS c1 c2) = MatS (shiftCmd c1) (shiftCmd c2)
  shiftCoTerm {is1} (CaseList c1 c2) = CaseList (shiftCmd c1) (shiftCmd {is1=Cons2 $ Cons2 is1} c2)
  shiftCoTerm             (AppC t e)   = AppC (shiftValue t) (shiftCoTerm e)
--  shiftCoTerm             (Prjl e1)    = Prjl $ shiftCoTerm e1
--  shiftCoTerm             (Prjr e2)    = Prjr $ shiftCoTerm e2
  shiftCoTerm {is1} (Out c) = Out $ shiftCmd {is1=Cons2 is1} c


