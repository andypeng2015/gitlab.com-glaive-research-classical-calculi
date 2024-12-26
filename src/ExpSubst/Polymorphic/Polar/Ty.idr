module ExpSubst.Polymorphic.Polar.Ty

import Data.List.Elem 
import Ctxs.SubList 

public export
data Kind : Type where 
  Set : Kind 
  Op : Kind 
--  Prod : Kind -> Kind -> Kind

public export
Ctx : Type 
Ctx = List Kind 

export infixr 5 ~>
mutual
  public export
  data Ty : Ctx -> Kind -> Ctx -> Type where 
    TVar   : Elem a g -> Ty g a d
    TCoVar : Elem a d -> Ty g a d 
    Zero   : Ty g k d
    One    : Ty g k d
    (~>)   : Ty g k d -> Ty g k d -> Ty g k d
    (+)    : Ty g k d -> Ty g k d -> Ty g k d
    Ten    : Ty g k d -> Ty g k d -> Ty g k d
    Mu     : Ty (Set :: g) Set d -> Ty g Set d
    Nu     : Ty g Op (Op :: d) -> Ty g Op d
    Exists : Ty (Set :: g) k d -> Ty g Set d
    Forall : Ty g k (Op :: d) -> Ty g Op d
    Bind : Ty g k d -> BiEnv g g' d d' -> Ty g' k d'

  public export
  0 Sub : Ctx -> Ctx -> Ctx -> Type
  Sub g g' d = forall a . Elem a g -> Ty g' a d 

  public export
  0 Stk : Ctx -> Ctx -> Ctx -> Type
  Stk g' d d' = forall a . Elem a d -> Ty g' a d' 

  public export
  data BiEnv : (g, g', d, d' : Ctx) -> Type where
    Env : IsSubList gr g' -> IsSubList dl d' -> Sub g g' dl -> Stk gr d d' -> BiEnv g g' d d' 

mutual
  public export
  kl : BiEnv x g y d -> BiEnv g g' d d' -> BiEnv x g' y d'
  kl (Env subg subd f f1) (Env subg' subd' g g1) = 
    Env Id Id 
    (kle subg' subd' (g1 . acts subd) f g) 
    (klc subg' subd' (g . acts subg) f1 g1)

  public export
  kle : IsSubList gr g' -> IsSubList dl d' 
    -> Stk gr suby d' -> Sub x g suby -> Sub g g' dl -> Sub x g' d'
  kle subg subd g1 f1 f2 = \a => bind (Env subg subd f2 g1) (f1 a)
  
  public export
  klc : IsSubList gr g' -> IsSubList dl d' -> Sub grx g' dl -> Stk grx y d -> Stk gr d d' -> Stk g' y d' 
  klc subg' subd' g f1 f2 = \a => bind (Env subg' subd' g f2) (f1 a)

  public export
  liftS : Sub ctx ctx' dl -> Sub (x :: ctx) (x :: ctx') dl 
  liftS f Here = TVar Here 
  liftS f (There y) = bind (Env Id Id (TVar . There) TCoVar) (f y)
  
  public export
  liftC : Stk g ctx ctx' -> Stk g (x :: ctx) (x :: ctx')
  liftC f Here = TCoVar Here  
  liftC f (There y) = bind (Env Id Id TVar (TCoVar . There)) (f y) 

  public export
  extl : BiEnv a a' b b' -> BiEnv (x :: a) (x :: a') b b'
  extl (Env x y g f1) = Env (ConsR x) y (liftS g) f1 

  public export
  extr : BiEnv a a' b b' -> BiEnv a a' (x :: b) (x :: b')
  extr (Env x y g f1) = Env x (ConsR y) g (liftC f1)  

  public export
  bind : BiEnv a a' b b' -> Ty a k b -> Ty a' k b' 
  bind (Env y z f g) (TVar x) = believe_me $ f x   -- TODO: Fix this
  bind (Env y z f g) (TCoVar x) = believe_me $ g x -- TODO: Fix this
  bind env Zero = Zero 
  bind env One = One
  bind env (x ~> y) = bind env x ~> bind env y 
  bind env (x + y) = bind env x + bind env y 
  bind env (Ten x y) = bind env x `Ten` bind env y 
  bind env (Mu x) = Mu $ bind (extl env) x 
  bind env (Exists x) =  Exists $ bind (extl env) x
  bind env (Bind t f) = bind (kl f env) t
  bind env (Forall x) = Forall $ bind (extr env) x
  bind env (Nu x) = Nu $ bind (extr env) x 

public export
IdEnv : BiEnv g g d d 
IdEnv = Env Id Id TVar TCoVar 


