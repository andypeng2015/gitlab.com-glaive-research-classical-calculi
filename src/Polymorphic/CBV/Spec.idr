module Polymorphic.CBV.Spec

import Ctxs.Thin 
import Polymorphic.Ty
import Polymorphic.Ctx
import Data.List.Elem 

mutual 
  public export
  data Cmd : (ks : List Kind) -> Ctx ks -> Ctx ks -> Type where
    C : {ty : Ty ks s} -> Term ks g ty d -> CoTerm ks g ty d -> Cmd ks g d 

  public export
  data Term : (ks : List Kind) -> Ctx ks -> Ty ks k -> Ctx ks -> Type where 
    Val : Value ks g a d   -> Term ks g a d 
    Mu  : Cmd ks g (a::d) -> Term ks g a d

  public export
  data Value : (ks : List Kind) -> Ctx ks -> Ty ks k -> Ctx ks -> Type where 
    Var : Elem ks g a -> Value ks g a d

    -- substitution in Value
    Pack  : (a : Ty ks s) -> {f : Ty (s :: ks) k} 
      -> Value ks g (subst1t f a) d  -> Value ks g (Exists s f) d
    In   : (f : Ty (Set :: ks) Set) -> Value ks g (subst1t f (Fix f)) d -> Value ks g (Fix f) d
--    PackF : Value ks g (TApp f a) d -> Value ks g (Exists' f) d

    -- Simply-typed
    Pair : Value ks g a d -> Value ks g b d -> Value ks g (Ten a b) d
    
    Inl : {x, y : Ty ks k} -> Value ks g x d -> Value ks g (Sum x y) d
    Inr : {x, y : Ty ks k} -> Value ks g y d -> Value ks g (Sum x y) d
    Lam  : Cmd ks (a::g) (b::d) -> Value ks g (a ~> b) d
    Triv : Value ks g One d

  public export
  data CoTerm : (ks : List Kind) -> Ctx ks -> Ty ks k -> Ctx ks -> Type where 
    Unpack  : {f : Ty (k::ks) s} 
            -> Cmd (k :: ks) (f :: k ::: g) (k:::d) -> CoTerm ks g (Exists k f) d 
    Out   : Cmd ks (subst1t f (Fix f) :: g) d -> CoTerm ks g (Fix f) d

    -- Simply-typed
    CoVar : Elem ks d a -> CoTerm ks g a d
    Empty : CoTerm n g ty d
    Mut   : Cmd ks (a :: g) d -> CoTerm ks g a d
    AppC  : Value ks g a d -> CoTerm ks g b d -> CoTerm ks g (a ~> b) d
    MatP  : {x, y : Ty ks k} -> Cmd ks (x::y::g) d -> CoTerm ks g (Ten x y) d
--    UnpackF : {f : Ty ks (s~~>Set)} -> Cmd ks (TApp f a :: g) d -> CoTerm ks g (Exists' f) d


BOOL : Ty g Set
BOOL = Sum One One

-- an object is `exists a . (a, a -> Bool)`
BoolObj : Ty [Set] Set
BoolObj = Ten (TVar Here) (TVar Here ~> BOOL)

notb : Value n g (Sum One One ~> Sum One One) d 

pack : {s : Kind} -> {a : Ty [] s} -> {f : Ty [s] k} ->  Cmd [] [subst1t f a] [Exists s f]
pack = C (Val $ Pack _ (Var Here)) (CoVar Here)  

-- Packs 'false' and 'not' into Obj. This is the correct one
packObj : Cmd [] [Ten BOOL (BOOL ~> BOOL)] [Exists Set BoolObj]
packObj = C (Val $ Pack BOOL $ (Pair (Inl Triv) notb)) (CoVar Here)

-- this is correct - all it can do is apply the function to its argument, 
-- without inspecting it
unpackObj' : Cmd [] [Exists Set BoolObj] [BOOL]
unpackObj' = 
  C (Val $ Var Here) 
    (Unpack $ 
      C (Val $ Var Here) 
        (MatP (C (Val $ Var $ There Here) (AppC (Var Here) (CoVar $ SK Here))))) 

--unpack : {s : Kind} -> {a : Ty [] s} -> {f : Ty [s] k} -> Cmd [] [Exists f] [subst1t f a] 
--unpack = C (Val $ Var Here) (Unpack $  C (Val $ Var Here) (CoVar Here))



subst1t : Cmd ks (x::g) d -> Value ks g x d -> Cmd ks g d

-- SystemF
--subTermTy1 : Term (k :: ks) (k ::: g) b -> (ty : Ty ks k) -> Term ks g (Clos b (Cons ty Id))

step : Cmd n g d -> Maybe (Cmd n g d)
-- new ones
step (C (Val (Pack a v)) (Unpack c)) = Just $ ?subx c a v 
--step (C (Val (PackF x)) (UnpackF y)) = Just $ subst1t y ?x''
step _ = Nothing 



{-
data Obj = forall a. (Show a) => Obj a

xs :: [Obj]
xs = [Obj 1, Obj "foo", Obj 'c']

doShow :: [Obj] -> String
doShow [] = ""
doShow ((Obj x):xs) = show x ++ doShow xs

-}