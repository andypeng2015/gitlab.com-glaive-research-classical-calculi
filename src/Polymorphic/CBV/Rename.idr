module Polymorphic.CBV.Rename

import Polymorphic.CBV.Term
import Ctxs.Thin 
import Ctxs.Thin2 
import Polymorphic.Ty
import Polymorphic.Ctx
import Data.List.Elem 

%default partial
-- This is incomplete and mostly here as a reference 
-- Implementing this would require a lot of equational reasoning

public export
convCmd : g = g' -> d = d' -> Cmd ks g d -> Cmd ks g' d' 
convCmd Refl Refl c = c 

public export
convTerm : g = g' -> a = a' -> d = d' -> Term ks g a d -> Term ks g' a' d' 
convTerm Refl Refl Refl t = t

public export
convCoTerm : g = g' -> a = a' -> d = d' -> CoTerm ks g a d -> CoTerm ks g' a' d' 
convCoTerm Refl Refl Refl t = t

public export
convValue : g = g' -> a = a' -> d = d' -> Value ks g a d -> Value ks g' a' d' 
convValue Refl Refl Refl t = t
{-}
mutual 
  rename : (t : Thin k l) -> Thin2 g t g' -> Thin2 d t d' 
        -> Cmd l g' d' -> Cmd k g d 

  renameTerm : (t : Thin k l) -> Thin2 g t g' -> Thin2 d t d' 
        ->  Term l g' a d' -> Term k g (renameTy t a) d 
  renameTerm r rg rd (Val x) = Val $ renameValue r rg rd x 
  renameTerm r rg rd (Mu c)  = Mu $ rename r rg (KeepT rd) c

  renameValue : (t : Thin k l) -> Thin2 g t g' -> Thin2 d t d' 
        ->  Value l g' a d' -> Value k g (renameTy t a) d 
  renameValue r rg rd (Var x) = Var $ renVar r rg x 
  renameValue r rg rd (Pack x y) 
    = Pack (renameTy r x) (convValue Refl ?e2 Refl $ renameValue r rg rd y)
  renameValue r rg rd (In x y) 
    = In (renameTy (Keep r) x) (convValue Refl ?es2 Refl $ renameValue r rg rd y)

  renameCoTerm : (t : Thin k l) -> Thin2 g t g' -> Thin2 d t d' 
        ->  CoTerm l g' a d' -> CoTerm k g (renameTy t a) d 
  renameCoTerm r rg rd (CoVar x) = CoVar $ renVar r rd x
  renameCoTerm r rg rd (Unpack x) 
    = Unpack $ ?smth --(convCmd ?s Refl $ rename r (KeepT rg) rd x)
