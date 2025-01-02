module Simple.CBV.Kinded

import Simple.CBV.Ty 

import Data.List.Elem
import Ctxs.SubList 
import Ctxs.Run 

data Kind : Type where 
  Val : Kind 
  Expr : Kind 

mutual 
  public export
  data Cmd : Ctx -> Ctx -> Type where 
    C :  {k : Kind} -> {a : Ty} -> Term k g a d -> CoTerm g a d -> Cmd g d
    Let : {a : Ty} -> Term Val g a d -> Cmd (a::g) d -> Cmd g d
    LetRec : {a : Ty} -> Term Val (a::g) a d -> Cmd (a::g) d -> Cmd g d

  public export
  data Term : Kind -> Ctx -> Ty -> Ctx -> Type where
    -- always Val
    Var  : Elem a g -> Term Val g a d
    Lam  : Cmd (a::g) (b::d) -> Term Val g (Imp a b) d
    FixV : Cmd (a::g) (a::d) -> Term Val g a d
    Init : Term Val g One d 
    Zero : Term Val g NAT d

    -- Preserves
    Inl : Term k g a d -> Term k g (Sum a b) d 
    Inr : Term k g b d -> Term k g (Sum a b) d 
    Succ : Term k g NAT d -> Term k g NAT d 
    
    -- Lub- need to implement...
    Pair : Term k g a d -> Term k g b d -> Term k g (Ten a b) d

    -- always complex
    Mu    : Cmd g (a::d) -> Term Expr g a d
    Pure  : Term Val g a d -> Term Expr g a d

  public export
  data CoTerm : Ctx -> Ty -> Ctx -> Type where
    CoVar : Elem a d -> CoTerm g a d
    Empty : CoTerm g a d
    Mut   : Cmd (a::g) d -> CoTerm g a d
    MatP  : {x, y : Ty} -> Cmd (x::y::g) d -> CoTerm g (Ten x y) d
    MatS  : {x : Ty} -> Cmd (x::g) d -> Cmd (y::g) d -> CoTerm g (Sum x y) d 
    AppC  : Term k g a d -> CoTerm g b d -> CoTerm g (Imp a b) d
    CaseList : Cmd g d
            -> Cmd (NAT :: LIST :: g) d
            -> CoTerm g LIST d

subst1 : Term Val g x d -> Cmd (x :: g) d -> Cmd g d

reduce : {g, d : Ctx} -> Cmd g d -> Run (Cmd g d)
reduce (C {k = Val} (Var x) s) = ?reduce_rhs_5
reduce (C {k = Val} (Lam x) s) = ?reduce_rhs_6
reduce (C {k = Val} (FixV x) s) = ?reduce_rhs_7
reduce (C {k = Val} (Inl x) (MatS y _)) = Ok $ subst1 x y
reduce (C {k = Val} (Inr x) (MatS _ z)) = Ok $ subst1 x z
reduce (C {k = Val} (Succ x) s) = ?reduce_rhs_12
reduce (C {k = Val} (Pair x y) s) = ?reduce_rhs_13
reduce (C {k = Expr} (Inl x) s) = Ok $ C x (Mut (C (Inl $ Var Here) (?wk s)))
reduce (C {k = Expr} (Inr x) s) = ?reduce_rhs_15
reduce (C {k = Expr} (Succ x) s) = ?reduce_rhs_16
reduce (C {k = Expr} (Pair x y) s) = ?reduce_rhs_17
reduce (C {k = Expr} (Mu x) s) = ?reduce_rhs_18
reduce (C {k = Expr} (Pure x) s) = ?reduce_rhs_19
reduce (Let x y) = ?reduce_rhs_1
reduce (LetRec x y) = ?reduce_rhs_2
reduce _ = Stop
