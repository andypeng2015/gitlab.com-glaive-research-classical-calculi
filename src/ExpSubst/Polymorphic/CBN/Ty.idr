module ExpSubst.Polymorphic.CBN.Ty

import Data.List.Elem 
import Ctxs.SubList 

export infixr 5 ~>

public export 
Name : Type 
Name = String 

public export 
Ctx : Type 
Ctx = List Name 

mutual  
  public export
  data Ty : Ctx -> Ctx -> Type where 
    TVar   : {s : Name} -> Elem s g -> Ty g d
    TCoVar : {s : Name} -> Elem s d -> Ty g d
    Zero : Ty n m
    One  : Ty n m
    (~>) : Ty a m -> Ty a m -> Ty a m
    (&&) : Ty a m -> Ty a m -> Ty a m
    Par  : Ty a m -> Ty a m -> Ty a m

    Forall : (s : Name) -> Ty n (s :: m) -> Ty n m
    Nu  : (s : Name) -> Ty n (s :: m) -> Ty n m

    Bind : Ty g d -> BiEnv g g' d d' -> Ty g' d'

  public export
  0 Sub : Ctx -> Ctx -> Ctx -> Type
  Sub g g' d = {s : String} -> Elem s g -> Ty g' d 

  public export
  0 Stk : Ctx -> Ctx -> Ctx -> Type
  Stk g' d d' = {s : String} -> Elem s d -> Ty g' d' 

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
  liftS : Sub ctx ctx' dl -> Sub (a :: ctx) (a :: ctx') dl 
  liftS f Here = TVar Here 
  liftS f (There y) = bind (Env Id Id (TVar . There) TCoVar) (f y)
  
  public export
  liftC : Stk g ctx ctx' -> Stk g (a :: ctx) (a :: ctx')
  liftC f Here = TCoVar Here  
  liftC f (There y) = bind (Env Id Id TVar (TCoVar . There)) (f y) 

  public export
  extl : BiEnv a a' b b' -> BiEnv (s :: a) (s :: a') b b'
  extl (Env x y g f1) = Env (ConsR x) y (liftS g) f1 

  public export
  extr : BiEnv a a' b b' -> BiEnv a a' (s :: b) (s :: b')
  extr (Env x y g f1) = Env x (ConsR y) g (liftC f1)  

  public export
  bind : BiEnv a a' b b' -> Ty a b -> Ty a' b' 
  bind (Env y z f g) (TVar x) = believe_me $ f x  -- TODO: Fix this
  bind (Env y z f g) (TCoVar x) = believe_me $ g x -- TODO: Fix this
  bind env Zero = Zero 
  bind env One = One
  bind env (x ~> y) = bind env x ~> bind env y 
  bind env (x && y) = bind env x && bind env y 
  bind env (Par x y) = bind env x `Par` bind env y 
  bind env (Nu s x) = Nu s $ bind (extr env) x 
  bind env (Forall s x) =  Forall s $ bind (extr env) x
  bind env (Bind t f) = bind (kl f env) t

public export
IdEnv : BiEnv g g d d 
IdEnv = Env Id Id TVar TCoVar 

public export
Env1 : Ty g d -> BiEnv g g (s :: d) d
Env1 t = Env Id Id TVar (\case 
  Here => t
  There n => TCoVar n) 
