module Polymorphic.TermCBV

import Ctxs.Thin 
import Ctxs.Thin2 
import Polymorphic.Ty
import Polymorphic.Ctx
import Data.List.Elem 

mutual 
  data Cmd : (ks : List Kind) -> Ctx ks -> Ctx ks -> Type where
    C : {ty : Ty ks s} -> Term ks g ty d -> CoTerm ks g ty d -> Cmd ks g d 

  data Term : (ks : List Kind) -> Ctx ks -> Ty ks k -> Ctx ks -> Type where 
    Val : Value ks g a d   -> Term ks g a d 
    Mu   : Cmd ks g (a::d) -> Term ks g a d

  data Value : (ks : List Kind) -> Ctx ks -> Ty ks k -> Ctx ks -> Type where 
    Var : Elem ks g a -> Value ks g a d

    -- substitution in Value
    Pack  : (a : Ty ks s) -> {f : Ty (s :: ks) k} 
      -> Value ks g (subst1 f a) d  -> Value ks g (Exists f) d
    In   : (a : Ty (Set :: ks) Set) -> Value ks g (subst1 f (Fix f)) d -> Value ks g (Fix f) d
--    PackF : Value ks g (TApp f a) d -> Value ks g (Exists' f) d

    -- Simply-typed
    Pair : Value ks g a d -> Value ks g b d -> Value ks g (Ten a b) d
    Inl : {x, y : Ty ks k} -> Value ks g x d -> Value ks g (Sum x y) d
    Inr : {x, y : Ty ks k} -> Value ks g y d -> Value ks g (Sum x y) d
    Lam  : Cmd ks (a::g) (b::d) -> Value ks g (a ~> b) d
    Triv : Value ks g One d

  data CoTerm : (ks : List Kind) -> Ctx ks -> Ty ks k -> Ctx ks -> Type where 
    Unpack  : {f : Ty (k::ks) s} 
            -> Cmd (k :: ks) (f :: k ::: g) (k:::d) -> CoTerm ks g (Exists f) d 
    Out   : Cmd ks (subst1 f (Fix f) :: g) d -> CoTerm ks g (Fix f) d

    -- Simply-typed
    CoVar : Elem ks d a -> CoTerm ks g a d
    Empty : CoTerm n g ty d
    Mut   : Cmd ks (a :: g) d -> CoTerm ks g a d
    AppC  : Value ks g a d -> CoTerm ks g b d -> CoTerm ks g (a ~> b) d
    MatP  : {x, y : Ty ks k} -> Cmd ks (x::y::g) d -> CoTerm ks g (Ten x y) d
--    UnpackF : {f : Ty ks (s~~>Set)} -> Cmd ks (TApp f a :: g) d -> CoTerm ks g (Exists' f) d

convCmd : g = g' -> d = d' -> Cmd ks g d -> Cmd ks g' d' 
convCmd Refl Refl c = c 

convTerm : g = g' -> a = a' -> d = d' -> Term ks g a d -> Term ks g' a' d' 
convTerm Refl Refl Refl t = t

convCoTerm : g = g' -> a = a' -> d = d' -> CoTerm ks g a d -> CoTerm ks g' a' d' 
convCoTerm Refl Refl Refl t = t

convValue : g = g' -> a = a' -> d = d' -> Value ks g a d -> Value ks g' a' d' 
convValue Refl Refl Refl t = t

mutual 
  rename : (t : Thin k l) -> Thin2 g t g' -> Thin2 d t d' 
        -> Cmd l g' d' -> Cmd k g d 
  rename r rg rd (C t c) = ?x000_0 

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
  renameValue r rg rd (Pair x y) = ?x0s_4
  renameValue r rg rd (Inl x)    = ?x0s_5
  renameValue r rg rd (Inr x)    = ?x0s_6
  renameValue r rg rd (Lam x)    = ?x0s_7
  renameValue r rg rd Triv       = Triv

  renameCoTerm : (t : Thin k l) -> Thin2 g t g' -> Thin2 d t d' 
        ->  CoTerm l g' a d' -> CoTerm k g (renameTy t a) d 
  renameCoTerm r rg rd (CoVar x) = CoVar $ renVar r rd x
  renameCoTerm r rg rd Empty = Empty
  renameCoTerm r rg rd (Mut x) = ?xls_2
  renameCoTerm r rg rd (Out x) = Out $ rename r (?f rg) rd x
  renameCoTerm r rg rd (Unpack x) 
    = Unpack $ ?smth --(convCmd ?s Refl $ rename r (KeepT rg) rd x)
  renameCoTerm r rg rd (AppC _ _)  = ?renameCoTerm_missing_case_1'
  renameCoTerm r rg rd (MatP _)    = ?renameCoTerm_missing_case_1s

BOOL : Ty g Set
BOOL = Sum One One

-- an object is `exists a . (a, a -> Bool)`
BoolObj : Ty [Set] Set
BoolObj = Ten (TVar Here) (TVar Here ~> BOOL)

notb : Value n g (Sum One One ~> Sum One One) d 

pack : {s : Kind} -> {a : Ty [] s} -> {f : Ty [s] k} ->  Cmd [] [subst1 f a] [Exists f]
pack = C (Val $ Pack _ (Var Here)) (CoVar Here)  

-- Packs 'false' and 'not' into Obj. This is the correct one
packObj : Cmd [] [Ten BOOL (BOOL ~> BOOL)] [Exists BoolObj]
packObj = C (Val $ Pack BOOL $ (Pair (Inl Triv) notb)) (CoVar Here)

-- this is correct - all it can do is apply the function to its argument, 
-- without inspecting it
unpackObj' : Cmd [] [Exists BoolObj] [BOOL]
unpackObj' = 
  C (Val $ Var Here) 
    (Unpack $ 
      C (Val $ Var Here) 
        (MatP (C (Val $ Var $ There Here) (AppC (Var Here) (CoVar $ SK Here))))) 

--unpack : {s : Kind} -> {a : Ty [] s} -> {f : Ty [s] k} -> Cmd [] [Exists f] [subst1 f a] 
--unpack = C (Val $ Var Here) (Unpack $  C (Val $ Var Here) (CoVar Here))



subst1 : Cmd ks (x::g) d -> Value ks g x d -> Cmd ks g d

-- SystemF
--subTermTy1 : Term (k :: ks) (k ::: g) b -> (ty : Ty ks k) -> Term ks g (Clos b (Cons ty Id))

step : Cmd n g d -> Maybe (Cmd n g d)
-- new ones
step (C (Val (Pack ty v)) (Unpack c)) = Just $ ?subx c ty v 
--step (C (Val (PackF x)) (UnpackF y)) = Just $ subst1 y ?x''
step _ = Nothing 



{-
data Obj = forall a. (Show a) => Obj a

xs :: [Obj]
xs = [Obj 1, Obj "foo", Obj 'c']

doShow :: [Obj] -> String
doShow [] = ""
doShow ((Obj x):xs) = show x ++ doShow xs

-}