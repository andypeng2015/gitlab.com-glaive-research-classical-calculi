import Ctxs.KNat
import Ctxs.KFin
import Polymorphic.CBV.Scoped.PolyTy
import Ctxs.Run 
import Ctxs.ThinNat 
import Ctxs.Thin2K
import Data.Fin 

data Value : (n : Nat) -> KNat n -> (m : Nat) -> KNat m -> Type where
  Var : KFin {n} g -> Value n g m d

data CoTerm : (n : Nat) -> KNat n -> (m : Nat) -> KNat m -> Type where

data IsSubKNat : {a, b : Nat} -> IsSubNat a b -> KNat a -> KNat b -> Type where
  IdK    :                       IsSubKNat         Id  l      l
  ConsRT : IsSubKNat s    l  m -> IsSubKNat        s  l  (S m)
  ConsRK : IsSubKNat s    l  m -> IsSubKNat        (ConsR s)  l  (K m)

data Env2 : (a : Nat) -> KNat a -> Env a b c 
        -> (b : Nat) -> KNat b -> (c : Nat) ->  KNat c -> Type where 
  NilV   : Env2 a g Nil Z Z b d 
  ConsV2  : Value a g b d -> (sub : IsSubNat b' b) -> IsSubKNat sub d' d -> Env2 a g env ity itrm b' d' -> Env2 a g env ity (S itrm) b' d'   
  ConsVK : (t : Ty a b) -> (sub : IsSubNat b b') -> IsSubKNat sub d d' -> Env2 a g env ity itrm b d  
    -> Env2 a g (ConsV t env) (S ity) (K itrm) b' d'

data CoEnv2 : (a : Nat) -> KNat a -> (b : Nat) -> KNat b 
         -> CoEnv a b c -> (c : Nat) -> KNat c -> Type where 
  NilC2   : CoEnv2 a g Z Z NilC b d 
  ConsC2  : CoTerm a g b d -> CoEnv2 a g ity itrm env b d -> CoEnv2 a g ity (S itrm) env b d   
  ConsCK  : (t : Ty a b) -> CoEnv2 a g ity itrm env b d  
    -> CoEnv2 a g (S ity) (K itrm) (ConsC t env) b d 


data BiEnv2 : (a', a, b, b' : Nat) -> BiEnv a' a b b' -> KNat a' -> KNat a -> KNat b -> KNat b' -> Type where 
  InEnv2 : (suba : IsSubNat al a') -> (subb : IsSubNat br b')
        -> (subg : IsSubKNat suba gl g') -> (IsSubKNat subb dr d')
        -> Env2 a' g' env a g br dr -> CoEnv2 al gl b d coenv b' d' 
        -> BiEnv2 a' a b b' (InEnv {subd=subb} env coenv) g' g d d'


rightAct2 :  {env : Env g h d} -> {th : Thin g' g} 
        -> Env2 g g2 env h h2 d d2 -> Thin2 g2' th g2 -> Env2 g' g2' (rightAct env th) h h2 d d2 

dropS2 : {env : Env a a' c} -> {g : KNat a} -> Env2 a g env a' g' c d -> Env2 a (S g) env a' g' c d
dropS2 e = rewrite a (eqDone env) in rightAct2 e wk2   

dropK : {a, a': Nat} -> {g : KNat a} -> {g' : KNat a'} -> {d : KNat b} -> {env : Env a a' b} 
      -> Env2 a g env a' g' b d -> Env2 (S a) (K g) (dropS env) a' g' b d
dropK s = rightAct2 s wk2K 

keepSK : {a, a', b : Nat} ->  {h : KNat a} -> {g' : KNat a'} -> {d : KNat b} -> {env : Env a a' b} -> {g : KNat a} 
          -> Env2 a g env a' g' b d -> Env2 (S a) (K g) (exl env) (S a') (K g') b d
keepSK env  = ConsVK (TVar $ FZ) ?snn ?ls (dropK env)

keepS : {env : Env a a' c} -> {g : KNat a} -> Env2 a g env a' g' c d -> Env2 a (S g) env a' (S g') c d
keepS env2 = ConsV2 (Var FZ) ?s1 ?s2 (dropS2 env2) 

--extl2 : {env : BiEnv a' a b b'} -> BiEnv2 a' a b b' env g' g d d' -> BiEnv2 a' a b b' env (S g') (S g) d d'
--extl2 {env=InEnv sub stk} (InEnv2 sa sb sg sd sub2 stk2)  
--  = InEnv2 ?sax ?sbx ?scx ?sdx (?why $ keepS {env=sub} ?e') stk2

extl2' : {env : BiEnv a' a b b'} -> {g' : KNat a'} -> BiEnv2 a' a b b' env g' g d d' -> BiEnv2 a' a b b' env (S g') (S g) d d'
extl2' {env=InEnv sub stk} (InEnv2 sa sb sg sd sub2 stk2) 
  = InEnv2 ?sax ?sbx ?scx ?sdx (ConsV2 (Var FZ) ?sub1 ?sub2 (dropS2 sub2)) stk2
{-}
extlk : {a', a, b, b' : Nat} -> {g' : KNat a'} -> {g : KNat a} -> {d : KNat b} -> {d' : KNat b'} 
    -> {env : BiEnv a' a b b'} -> BiEnv2 a' a b b' env g' g d d' -> BiEnv2 (S a') (S a) b b' (extl env) (K g') (K g) d d'
extlk (InEnv2 sa sb sg sd x y) = InEnv2 ?sax' ?sbx' ?scx' ?sdx' (keepSK sb x) y 
{-}