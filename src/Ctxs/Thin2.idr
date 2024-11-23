module Ctxs.Thin2 
import Ctxs.Thin 

import Polymorphic.Ctx 
import Polymorphic.Ty 

public export
data Thin2 : Ctx n -> Thin n m -> Ctx m -> Type where 
  Done2  : Thin2 m Stop m
  DropT  : Thin2 m s n -> Thin2 (x :: m)         s   n
  DropK  : Thin2 m s n -> Thin2 (x ::: m)  (Drop s)  n

  KeepK : Thin2 m s n -> Thin2 (x ::: m) (Keep s) (x ::: n)
  KeepT : Thin2 m s n -> Thin2 (renameTy s x :: m) s (x :: n) 


-- Equations for renamings, taken from: https://github.com/AndrasKovacs/system-f-omega/blob/master/TypeProofs.agda

renId : (o : Thin g g) -> (t : Ty g a) -> renameTy o t = t
renId o (TVar x)   = ?renId_rhs_0
renId o (Forall x) = ?renId_rhs_1
renId o (Exists x) = ?renId_rhs_2
renId o (Fix x)    = ?renId_rhs_3
renId o (TFun x)   = ?renId_rhs_4
renId o (TApp x y) = cong2 TApp (renId o x) (renId o y)
renId o One        = Refl
renId o (Ten x y)  = cong2 Ten (renId o x) (renId o y)
renId o (Sum x y)  = cong2 Sum (renId o x) (renId o y)
renId o (x ~> y)   = cong2 (~>) (renId o x) (renId o y)

public export
renRefl : (t : Ty [] a) -> renameTy Stop t = t 
renRefl t = renId Stop t

public export
renComp : renameTy o (renameTy o' t) = renameTy (comp o o') t

public export
renDrop : renameTy DropT (renameTy s ty) = renameTy (Drop s) ty
renDrop = ?renDrop_rhs

public export
renTop : renameTy DropT (renameTy s el) = renameTy (Keep s) (renameTy DropT el)

public export
convElem : a = a' -> Elem ks g a -> Elem ks g a'
convElem Refl x = x

public export
renVar : (t : Thin g d) -> Thin2 g' t d' 
      -> Elem d d' ty -> Elem g g' (renameTy t ty)
renVar Stop Done2 v              = convElem (sym (renRefl ty) ) v
renVar t (DropT x) v             = There $ renVar t x v
renVar (Drop s) (DropK x) v      = convElem renDrop  (SK (renVar s x v))
renVar (Keep s) (KeepK x) (SK v) = convElem renTop   (SK (renVar s x v))
renVar t (KeepT x) Here          = Here
renVar t (KeepT x) (There y)     = There $ renVar t x y
