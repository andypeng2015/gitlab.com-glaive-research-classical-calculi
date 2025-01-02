module Polymorphic.CBN.Term

import Polymorphic.Ty
import Polymorphic.Ctx
import Data.List.Elem

mutual 
  data Cmd : (ks : List Kind) -> Ctx ks -> Ctx ks -> Type where
    C : {ty : Ty ks s} -> Term ks g ty d -> CoTerm ks g ty d -> Cmd ks g d 

  data CoTerm : (ks : List Kind) -> Ctx ks -> Ty ks k -> Ctx ks -> Type where 
    Mut   : Cmd ks (a :: g) d -> CoTerm ks g a d
    CoVal : Stack ks g a d -> CoTerm ks g a d 

  data Stack : (ks : List Kind) -> Ctx ks -> Ty ks k -> Ctx ks -> Type where 
    CoVar : Elem ks d a -> Stack ks g a d
    Out   : Stack ks g (subst1t f (Fix f)) d -> Stack ks g (Fix f) d

    -- left intro for Forall works on a stack and substitutes
    LTLam  : (a : Ty ks k) -> {f : Ty (k :: ks) s} 
      -> Stack ks g (subst1t f a) d -> Stack ks g (Forall f) d
    -- left intro is different to TApp, but also substitutes, that's why I got confused
    AppC  : Term ks g a d -> Stack ks g b d  -> Stack ks g (a ~> b) d
    Empty : Stack ks g ty d

  data Term : (ks : List Kind) -> Ctx ks -> Ty ks k -> Ctx ks -> Type where 
    Var : Elem ks g a -> Term ks g a d

    Mu  : Cmd ks g (a::d) -> Term ks g a d
    In  : Cmd ks g (subst1t f (Fix f)  :: d) -> Term ks g (Fix f) d 
    CoIter : Cmd ks g (subst1t f b :: d) -> Term ks g (Fix f) d 

    Lam : Cmd ks (a::g) (b::d) -> Term ks g (a ~> b) d

    -- right intro for forall is TLam, it works on a command and creates a value
    RTLam  : {f : Ty (k :: ks) s} 
      -> Cmd (k :: ks) (k ::: g) (f :: k ::: d) -> Term ks g (Forall f) d    

BOOL : Ty g Set
BOOL = Sum One One

idBool : Cmd [] [BOOL] [BOOL]
idBool = C (Var Here) (CoVal $ CoVar Here)

shiftTerm : Term ks g ty d -> Term ks g ty (ty :: d)

ImpR : {a, b : _} -> Cmd ks (a::g) (b::d) -> Cmd ks g ((a ~> b) :: d)
ImpR c =
  C (shiftTerm $ Lam c) (CoVal $ CoVar Here)

idAny : Cmd [Set] (TVar Here :: Set ::: Nil) (TVar Here:: Set ::: Nil)
idAny = C (Var Here) (CoVal $ CoVar Here) 

idForall : Cmd [] Nil [Forall {k=Set} (TVar Here ~> TVar Here)]
idForall = let 
  lam = ImpR idAny  
  r = shiftTerm $ RTLam {k=Set,ks=[], f=(TVar Here ~> TVar Here)} lam in 
    C r (CoVal $ CoVar Here) 

idBool' : Cmd [] [BOOL] [BOOL] 
--idBool' = C?x0000

{-}

idApp : Cmd [] [Forall {k=Set} (TVar Here ~> TVar Here)] [BOOL ~> BOOL]
idApp = 
  C (Var Here) 
    (CoVal $ LTLam BOOL $ CoVar Here)

spec : {s : Kind} -> {a : Ty [] s} -> {f : Ty [s] k} 
    ->  Cmd [] [Forall f] [] 
--spec = C (Var Here) (CoVal $ TLam a (CoVar ?lsxs))

unspec : {s : Kind} -> {a : Ty [] s} -> {f : Ty [s] k} 
      -> Cmd [] [subst1t f a]  [Forall f]
--unspec = C (TApp $ C (Var Here) (CoVal $ CoVar Here)) (CoVal $ CoVar Here) 

-- SystemF
--subTermTy1 : Term (k :: ks) (k ::: g) b -> (ty : Ty ks k) -> Term ks g (Clos b (Cons ty Id))

--subst1t : Cmd ks (x::g) d -> Value ks g x d -> Cmd ks g d

step : Cmd n g d -> Maybe (Cmd n g d)
-- new ones
--step (C (TApp c) (CoVal $ (TLam ty s)))  = Just $ ?cosub c ty s 
--step (C (TApp z) (CoVal $ (TLam' x y))) = Just $ ?mismatch 
----step (C (Val (PackF x)) (UnpackF y)) = Just $ subst1t y ?x''
---- Standard, ignore
--step (C (Mu x) y) = ?step_rhs_2
--step (C (Val x) (Mut t)) = ?step_rhs_1
--step (C (Val (In a x)) (Out y)) = Just $ subst1t y x
--step (C (Val (Pair x z)) y) = ?step_rhs_1'_4
--step (C (Val (Inl x)) y) = ?step_rhs_1'_5
--step (C (Val (Inr x)) y) = ?step_rhs_1'_6
--step (C (Val (Lam x)) y) = ?step_rhs_1'_7
--step (C (Val Triv) y) = ?step_rhs_1'_8
step (C _ y) = Nothing 
{-}
--  TApp : {b : Ty (s :: ks) t} -> Term ks g (Forall b) 
--      -> (a : Ty ks s) -> Term ks g (subst1t b a)

--  Let2 : {b : Ty (k :: ks) s} -> Term (k :: ks) (k ::: g) b 
--      -> (a : Ty ks k) -> Term ks g (subst1t b a) 


{-
data Obj = forall a. (Show a) => Obj a

xs :: [Obj]
xs = [Obj 1, Obj "foo", Obj 'c']

doShow :: [Obj] -> String
doShow [] = ""
doShow ((Obj x):xs) = show x ++ doShow xs

-}