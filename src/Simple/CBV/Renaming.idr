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
  rename _ _ (Comb2 _ _ _) = ?rensame_missing_case_1
  rename _ _ (Comb3 _ _ _ _) = ?rename_missing_csase_1

  public export
  renameTerm : Thin g' g -> Op Thin d d' -> Term g a d -> Term g' a d'
  renameTerm tht thc (Val v) = Val $ renameValue tht thc v
  renameTerm tht thc (Mu c) = Mu $ rename tht (Keep thc) c

  public export
  renameValue : Thin g' g -> Op Thin d d' -> Value g a d -> Value g' a d'
  renameValue tht thc (Var x)    = Var $ renVar tht x
  renameValue tht thc (Pair x y) = Pair (renameValue tht thc x) (renameValue tht thc y)
  renameValue tht thc (Inl x)    = Inl $ renameValue tht thc x
  renameValue tht thc (Inr x)    = Inr $ renameValue tht thc x
  renameValue tht thc (Lam x)    = Lam $ rename (Keep tht) (Keep thc) x
  renameValue _ _ Zero = Zero
  renameValue tht thc (Succ t) = Succ $ renameValue tht thc t
  renameValue _ _ Init = Init
  renameValue _ _ Nil = Nil
  renameValue tht thc (Cons a m) = Cons (renameValue tht thc a) (renameValue tht thc m)
  renameValue tht thc (FixV c) =  ?as --FixV $ renameValue (Keep tht) thc c

  public export
  renameCoTerm : Thin g' g -> Op Thin d d' -> CoTerm g a d -> CoTerm g' a d'
  renameCoTerm tht thc (CoVar x)  = CoVar $ renVar thc x
  renameCoTerm tht thc Empty      = Empty
  renameCoTerm tht thc (Mut x)    = Mut $ rename (Keep tht) thc x
  renameCoTerm tht thc (MatP x)   = MatP $ rename (Keep (Keep tht)) thc x
  renameCoTerm tht thc (MatS x y) = MatS (rename (Keep tht) thc x) (rename (Keep tht) thc y)
  renameCoTerm tht thc (AppC x y) = AppC (renameValue tht thc x) (renameCoTerm tht thc y)
  renameCoTerm tht thc (CaseList a m)
    = CaseList (rename tht thc a) (rename (Keep (Keep tht)) thc m)
