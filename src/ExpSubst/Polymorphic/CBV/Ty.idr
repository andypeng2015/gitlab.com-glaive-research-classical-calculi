module ExpSubst.Polymorphic.CBV.Ty

import Data.Fin 
import Ctxs.SubNat 

export infixr 5 ~>

mutual  
  public export
  data Ty : Nat -> Nat -> Type where 
    TVar   : Fin n -> Ty n m
    TCoVar : Fin m -> Ty n m 
    Zero : Ty n m
    One  : Ty n m
    (~>) : Ty a m -> Ty a m -> Ty a m
    (+)  : Ty a m -> Ty a m -> Ty a m
    Ten  : Ty a m -> Ty a m -> Ty a m

    Fix    : Ty (S n) m -> Ty n m
    Exists : Ty (S n) m -> Ty n m

    Bind : Ty g d -> BiEnv g g' d d' -> Ty g' d'

  public export
  0 Sub : Nat -> Nat -> Nat -> Type
  Sub g g' d = Fin g -> Ty g' d 

  public export
  0 Stk : Nat -> Nat -> Nat -> Type
  Stk g' d d' = Fin d -> Ty g' d' 

  public export
  data BiEnv : (g, g', d, d' : Nat) -> Type where
    Env : IsSubNat gr g' -> IsSubNat dl d' -> Sub g g' dl -> Stk gr d d' -> BiEnv g g' d d' 


public export
mapBiEnvS : ({0 dl : Nat} -> Sub g1 g2 dl -> Sub (S g1) (S g2) dl) -> BiEnv g1 g2 d1 d2 -> BiEnv (S g1) (S g2) d1 d2 
mapBiEnvS f (Env x y g f1) = Env (ConsR x) y (f g) f1  

public export
mapBiEnvC : ({0 g : Nat} -> Stk g d1 d2 -> Stk g (S d1) (S d2)) -> BiEnv g1 g2 d1 d2 -> BiEnv g1 g2 (S d1) (S d2) 
mapBiEnvC f (Env x y g f1) = Env x (ConsR y) g (f f1)  

mutual
  public export
-- TODO: refactor in a nicer way
--  kl : BiEnv x g y d -> BiEnv g g' d d' -> BiEnv x g' y d'
--  kl (Env subg subd f f1) (Env subg' subd' g g1) = 
--    Env Id Id 
--      (bind (Env subg' subd' g (g1 . acts subd)) . f) 
--      (bind (Env subg' subd' (g . acts subg) g1) . f1)

  kl : BiEnv x g y d -> BiEnv g g' d d' -> BiEnv x g' y d'
  kl (Env subg subd f f1) (Env subg' subd' g g1) = 
    Env Id Id 
    (kle subg' subd' (g1 . acts subd) f g) 
    (klc subg' subd' (g . acts subg) f1 g1)

  public export
  kle : IsSubNat gr g' -> IsSubNat dl d' 
    -> Stk gr suby d' -> Sub x g suby -> Sub g g' dl -> Sub x g' d'
  kle subg subd g1 f1 f2 = \a => bind (Env subg subd f2 g1) (f1 a)
  
  public export
  klc : IsSubNat gr g' -> IsSubNat dl d' -> Sub grx g' dl -> Stk grx y d -> Stk gr d d' -> Stk g' y d' 
  klc subg' subd' g f1 f2 = \a => bind (Env subg' subd' g f2) (f1 a)

  public export
  liftS : Sub ctx ctx' dl -> Sub (S ctx) (S ctx') dl 
  liftS f FZ = TVar FZ 
  liftS f (FS y) = bind (Env Id Id (TVar . FS) TCoVar) (f y)
  
  liftC : Stk g ctx ctx' -> Stk g (S ctx) (S ctx')
  liftC f FZ = TCoVar FZ  
  liftC f (FS y) = bind (Env Id Id TVar (TCoVar . FS)) (f y) 

  public export
  extl : BiEnv a a' b b' -> BiEnv (S a) (S a') b b'
  extl env = mapBiEnvS liftS env 

  extr : BiEnv a a' b b' -> BiEnv a a' (S b) (S b')
  extr env = mapBiEnvC liftC env 

  public export
  bind : BiEnv a a' b b' -> Ty a b -> Ty a' b' 
  bind (Env y z f g) (TVar x) = believe_me $ f x
  bind (Env y z f g) (TCoVar x) = believe_me $ g x
  bind env Zero = Zero 
  bind env One = One
  bind env (x ~> y) = bind env x ~> bind env y 
  bind env (x + y) = bind env x + bind env y 
  bind env (Ten x y) = bind env x `Ten` bind env y 
  bind env (Fix x) = Fix $ bind (extl env) x 
  bind env (Exists x) =  Exists $ bind (extl env) x
  bind env (Bind t f) = bind (kl f env) t

public export
IdEnv : BiEnv g g d d 
IdEnv = Env Id Id TVar TCoVar 

public export
Env1 : Ty g d -> BiEnv (S g) g d d 
Env1 t = Env Id Id (\case 
  FZ => t
  FS n => TVar n) TCoVar
  