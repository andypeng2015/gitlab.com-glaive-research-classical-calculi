module Polymorphic.Term
import Polymorphic.Ty
import Data.List.Elem 
import Data.List.Quantifiers
import Data.Singleton 

data Ctx : List Kind -> Type where 
  Nil   : Ctx []
  (::)  : Ty g k -> Ctx g -> Ctx g 
  (:::) : (k : Kind) -> Ctx g -> Ctx (k :: g)

data Elem : (ks : List Kind) -> Ctx ks -> Ty ks n -> Type where 
  Here  :                     Elem ks (x :: xs) x
  There : Elem ks xs x     -> Elem ks (y :: xs) x
  SK    : Elem ks xs el    -> Elem (a :: ks) (a ::: xs) (?wk el) 

mutual 
  data Cmd : (ks : List Kind) -> Ctx ks -> Ctx ks -> Type where
    C : {ty : Ty ks s} -> Term ks g ty d -> CoTerm ks g ty d -> Cmd ks g d 

  data Term : (ks : List Kind) -> Ctx ks -> Ty ks k -> Ctx ks -> Type where 
    Val : Value ks g a d   -> Term ks g a d 
    Mu   : Cmd ks g (a::d) -> Term ks g a d

  data Value : (ks : List Kind) -> Ctx ks -> Ty ks k -> Ctx ks -> Type where 
    Var : Elem ks g a -> Value ks g a d

    Pack  : (a : Ty ks s) -> Value ks g (subst1 f a) d -> Value ks g (Exists f) d    
    PackF : Value ks g (TApp f a) d -> Value ks g (Exists' f) d

    In   : (a : Ty (Set :: ks) Set) -> Value ks g (subst1 f (Fix f)) d -> Value ks g (Fix f) d


  --    TLam : Cmd (Set :: ks) (Set ::: g) (Set ::: d) -> Value ks g (Forall b) d
  --  TLam : {b : Ty (k :: ks) s} -> Term (k :: ks) (k ::: g) b 
  --      -> Term ks g (Forall b)

    -- Simply-typed
    Pair : Value ks g a d -> Value ks g b d -> Value ks g (Ten a b) d
    Inl : {x, y : Ty ks k} -> Value ks g x d -> Value ks g (Sum x y) d
    Inr : {x, y : Ty ks k} -> Value ks g y d -> Value ks g (Sum x y) d
    Lam  : Cmd ks (a::g) (b::d) -> Value ks g (a ~> b) d
    Triv : Value ks g One d 

  data CoTerm : (ks : List Kind) -> Ctx ks -> Ty ks k -> Ctx ks -> Type where 
    CoVar : Elem ks d a -> CoTerm ks g a d
    Empty : CoTerm n g ty d
    Mut   : Cmd ks (a :: g) d -> CoTerm ks g a d
    Out   : Cmd ks (subst1 f (Fix f) :: g) d -> CoTerm ks g (Fix f) d
    Unpack  : {t : Ty ks s} -> {f : Ty (s::ks) k} -> Cmd ks (subst1 f t :: g) d -> CoTerm ks g (Exists f) d 
    UnpackF : {f : Ty ks (s~~>Set)} -> Cmd ks (TApp f a :: g) d -> CoTerm ks g (Exists' f) d

--    Spec : 

BOOL : Ty g Set
BOOL = Sum One One

-- an object is exists a . (a, a -> Bool)
BoolObj : Ty [Set] Set
BoolObj = (Ten (TVar Here) (TVar Here ~> BOOL))

not : Value [] g (Sum One One ~> Sum One One) d 

pack : {a : Ty [] s} -> {f : Ty [s] k} -> Cmd [] [subst1 f a] [Exists f]
pack = C (Val $ Pack _ (Var Here)) (CoVar Here)  

-- Packs 'false' and 'not' into Obj
packObj : Cmd [] [Ten BOOL (BOOL ~> BOOL)] [Exists BoolObj]
packObj = C (Val $ Pack BOOL $ (Pair (Inl Triv) not)) (CoVar Here)

--ex : Cmd [] [] [] 
--ex = let p = pack Obj in ?x0

unpack : {s : Kind} -> {a : Ty [] s} -> {f : Ty [s] k} -> Cmd [] [Exists f] [subst1 f a] 
unpack = C (Val $ Var Here) (Unpack $  C (Val $ Var Here) (CoVar Here))

-- unpacks BoolObj and returns the insides instantiated to BOOL
unpackObj : Cmd [] [Exists BoolObj] [Ten BOOL (BOOL ~> BOOL)]
unpackObj = C (Val $ Var Here) (Unpack $ C (Val $ Var Here) (CoVar Here)) 

pack' : {f : Ty [] (s~~>Set)} -> Cmd [] [TApp f a] [Exists' f]
pack' = C (Val $ PackF $ Var Here) (CoVar Here)  


subst1 : Cmd ks (x::g) d -> Value ks g x d -> Cmd ks g d

step : Cmd n g d -> Maybe (Cmd n g d)
-- new ones
step (C (Val (Pack b x)) (Unpack y)) = Just $ subst1 y ?x' 
step (C (Val (PackF x)) (UnpackF y)) = Just $ subst1 y ?x''
-- Standard, ignore
step (C (Mu x) y) = ?step_rhs_2
step (C (Val x) (Mut t)) = ?step_rhs_1
step (C (Val (In a x)) (Out y)) = Just $ subst1 y x
step (C (Val (Pair x z)) y) = ?step_rhs_1'_4
step (C (Val (Inl x)) y) = ?step_rhs_1'_5
step (C (Val (Inr x)) y) = ?step_rhs_1'_6
step (C (Val (Lam x)) y) = ?step_rhs_1'_7
step (C (Val Triv) y) = ?step_rhs_1'_8
step (C _ y) = Nothing 

--  TApp : {b : Ty (s :: ks) t} -> Term ks g (Forall b) 
--      -> (a : Ty ks s) -> Term ks g (subst1 b a)

--  Let2 : {b : Ty (k :: ks) s} -> Term (k :: ks) (k ::: g) b 
--      -> (a : Ty ks k) -> Term ks g (subst1 b a) 

