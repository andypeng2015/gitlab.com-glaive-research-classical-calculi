module Simple.CBV.Renaming 

import Simple.CBV.Ty 
import Simple.CBV.Term 
import Ctxs.Thin 

mutual
  public export
  rename : Thin g' g -> Op Thin d d' -> Cmd g d -> Cmd g' d' 
  rename tht thc (C t c) 
    = C (renameTerm tht thc t) (renameCoTerm tht thc c) 
  rename tht thc (Let t c) = 
    Let (renameValue tht thc t) (rename (Keep tht) thc c)
  rename _ _ (LetRec _ _) = ?rename_missing_case_1

  public export
  renameTerm : Thin g' g -> Op Thin d d' -> Term g a d -> Term g' a d' 
  renameTerm tht thc (Val v) = Val $ renameValue tht thc v
  renameTerm tht thc (Mu c) = Mu $ rename tht (Keep thc) c

  public export
  renameValue : Thin g' g -> Op Thin d d' -> Value g a d -> Value g' a d' 
  renameValue tht thc (Var x)    = Var $ renVar tht x  
  renameValue tht thc (Pairs ps) = Pairs $ ?map (renameValue tht thc) ps 
  renameValue tht thc (Inj e x)  = Inj e (renameValue tht thc x) 
  renameValue tht thc (InjV e x)  = InjV e (renameValue tht thc x) 
  renameValue tht thc (Lam x)    = Lam $ rename (Keep tht) (Keep thc) x
  renameValue _ _ Zero = Zero
  renameValue tht thc (Succ t) = Succ $ renameValue tht thc t 
  renameValue _ _ Nil = Nil
  renameValue tht thc (Cons a m) = Cons (renameValue tht thc a) (renameValue tht thc m)
  renameValue tht thc (FixV c) =  ?as --FixV $ renameValue (Keep tht) thc c
  renameValue tht thc (FixV' c) =  ?asx --FixV $ renameValue (Keep tht) thc c

  public export
  renameCoTerm : Thin g' g -> Op Thin d d' -> CoTerm g a d -> CoTerm g' a d' 
  renameCoTerm tht thc (CoVar x)  = CoVar $ renVar thc x  
  renameCoTerm tht thc Empty      = Empty 
  renameCoTerm tht thc (Mut x)    = Mut $ rename (Keep tht) thc x  
  renameCoTerm tht thc (MatchNPair ps) = ?renameCoTerm_missing_case_1
  renameCoTerm tht thc (MatchCase cs) = ?renameCoTerm_missing_case_2
  renameCoTerm tht thc (MatchVar _) = ?renameCosTerm_missing_case_1

--  renameCoTerm tht thc (MatP x)   = MatP $ rename (Keep (Keep tht)) thc x 
--  renameCoTerm tht thc (MatS x y) = MatS (rename (Keep tht) thc x) (rename (Keep tht) thc y) 

  renameCoTerm tht thc (AppC x y) = AppC (renameValue tht thc x) (renameCoTerm tht thc y)
  renameCoTerm tht thc (CaseList a m) 
    = CaseList (rename tht thc a) (rename (Keep (Keep tht)) thc m)
