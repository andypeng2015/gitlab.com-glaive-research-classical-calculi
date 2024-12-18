module Polymorphic.CBV.Renaming

import Ctxs.KNat
import Ctxs.KFin
import Polymorphic.CBV.Ty
import Ctxs.Run 
import Ctxs.ThinNat 
import Ctxs.Thin2K
import Ctxs.Thin2KOp
import Data.Fin
import Polymorphic.CBV.Term 

mutual 
  public export
  rename : {a', a, b, b' : Nat} -> {g' : KNat a'} -> {g : KNat a} 
            -> {d : KNat b} -> {d' : KNat b'} -> (t : Thin a' a) -> (t' : Op Thin b b') 
        -> Thin2 g' t g -> Thin2Op d t' d' -> Cmd a g b d -> Cmd a' g' b' d' 
  rename t t' t2 t2' (C x y) = C (renTerm t t' t2 t2' x) (renCoTerm t t' t2 t2' y)
  rename t t' t2 t2' (Let ty v c) = Let (renTy t t' ty) (renValue t t' t2 t2' v) (rename t t' (KeepT t2) t2' c)
  rename t t' t2 t2' (LetRec ty v c) = ?x00 --Let (renTy t t' ty) (renValue t t' t2 t2' v) (rename t t' (KeepT t2) t2' c)

  public export
  renTerm : {a', a, b, b' : Nat} -> {g' : KNat a'} -> {g : KNat a} 
            -> {d : KNat b} -> {d' : KNat b'} -> (t : Thin a' a) -> (t' : Op Thin b b') 
        -> Thin2 g' t g -> Thin2Op d t' d' -> Term a g b d -> Term a' g' b' d' 
  renTerm t t' t2 t2' (Val x) = Val $ renValue t t' t2 t2' x 
  renTerm t t' t2 t2' (Mu x y) = Mu (renTy t t' x) (rename t t' t2 (KeepT t2') y)

  public export
  renCoTerm : {a', a, b, b' : Nat} -> {g' : KNat a'} -> {g : KNat a} 
            -> {d : KNat b} -> {d' : KNat b'} ->  (t : Thin a' a) -> (t' : Op Thin b b') 
        -> Thin2 g' t g -> Thin2Op d t' d' -> CoTerm a g b d -> CoTerm a' g' b' d' 
  renCoTerm t t' tht thc (CoVar x)      = CoVar $ renVar t' thc x  
  renCoTerm t t' tht thc Empty          = Empty 
  renCoTerm t t' tht thc (Mut a x)      = Mut (renTy t t' a) $ rename t t' (KeepT tht) thc x  
  renCoTerm t t' tht thc (MatP a b x)   = MatP (renTy t t' a) (renTy t t' b) $ rename t t' (KeepT (KeepT tht)) thc x 
  renCoTerm t t' tht thc (MatS a b x y) = MatS (renTy t t' a) (renTy t t' b) (rename t t' (KeepT tht) thc x) (rename t t' (KeepT tht) thc y) 
  renCoTerm t t' tht thc (AppC x y)     = AppC (renValue t t' tht thc x) (renCoTerm t t' tht thc y)
  renCoTerm t t' t2 t2' (Out f x)       = Out (renTy (Keep t) t' f) (rename t t' (KeepT t2) t2' x) 
  renCoTerm t t' t2 t2' (Unpack f x)    = Unpack (renTy (Keep t) t' f) $ rename (Keep t) t' (KeepT $ KeepK t2) t2' x

  public export
  renValue : {a', a, b, b' : Nat} -> {g' : KNat a'} -> {g : KNat a} 
            -> {d : KNat b} -> {d' : KNat b'} -> (t : Thin a' a) -> (t' : Op Thin b b') 
        -> Thin2 g' t g -> Thin2Op d t' d' -> Value a g b d -> Value a' g' b' d' 
  renValue t t' tht thc (Var x)     = Var $ renVar t tht x  
  renValue t t' tht thc (Pair x y)  = Pair (renValue t t' tht thc x) (renValue t t' tht thc y) 
  renValue t t' tht thc (Inl x)     = Inl $ renValue t t' tht thc x
  renValue t t' tht thc (Inr x)     = Inr $ renValue t t' tht thc x 
  renValue t t' tht thc (Lam a b x) = Lam (renTy t t' a) (renTy t t' b) $ rename t t' (KeepT tht) (KeepT thc) x
  renValue t t' t2 t2' Triv         = Triv
  renValue t t' t2 t2' (In x)       = In $ renValue t t' t2 t2' x
  renValue t t' t2 t2' (Pack x y)   = Pack (renTy t t' x) (renValue t t' t2 t2' y)
  renValue t t' t2 t2' (FixV x y)   = FixV (renTy t t' x) (rename t t' (KeepT t2) (KeepT t2') y)

