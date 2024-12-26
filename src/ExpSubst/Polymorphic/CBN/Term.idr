module ExpSubst.Polymorphic.CBN.Term 

import Data.Fin 
import Ctxs.SubNat 
import Ctxs.KNat
import Ctxs.KFin
import Ctxs.SubKNat
import Ctxs.Run 
import ExpSubst.Polymorphic.CBN.Ty 

mutual
  public export
  data Cmd : KNat ls -> KNat rs -> Type where
    C : Term g d -> CoTerm g d -> Cmd g d
    Let : {bienv : BiEnv ls ls' rs rs'} -> Cmd g d -> BiEnv2 bienv g g' d d' -> Cmd g' d'

  public export
  data Term : KNat ls -> KNat rs -> Type where 
    Var : KFin {n} g -> Term g d
    MutN  : (a : Ty ls rs) -> Cmd {ls=ls, rs=rs} g (S d) -> Term g d
    MatR  : (a, b : Ty ls rs) -> Cmd {ls=ls, rs=rs} g (S d) -> Cmd  g (S d) -> Term g d  
    MatPar : (a, b : Ty ls rs) -> Cmd {ls=ls, rs=rs} g (S (S d)) -> Term  g d
    RTLam  : (f : Ty ls (S rs))
      -> Cmd {ls=ls, rs= S rs} g (S (K d)) -> Term  g d    
    InN : (f : Ty ls (S rs)) -> Cmd {ls=ls, rs=rs} g (S d) -> Term g d 
    LamN : (a : Ty ls rs) -> (b : Ty ls rs)  
      -> Cmd {ls=ls, rs=rs} (S g) (S d) -> Term g d

  public export
  data Stack : KNat ls -> KNat rs -> Type where 
    CoVar : KFin {n=m} d -> Stack g d
    Empty : Stack g d
    Fst : Stack g d -> Stack g d 
    Snd : Stack g d -> Stack g d 
    Para : Stack g d -> Stack g d -> Stack g d
    TLam : (a : Ty ls rs) ->  
      Stack {ls=ls, rs=rs} g d  -> Stack g d
    OutN : Stack g d -> Stack g d
    AppN : Term g d -> Stack g d -> Stack g d

{- Nary Times
  Proj : {0 types : Vect (S n) (Pair String Ty)}
      -> (  rec   : Razor g (TyRecord types))
      -> (  label : String)
      -> (  idx   : Elem (label, type) types)
                 -> Razor g type
-}
  public export
  data CoTerm : KNat ls -> KNat rs -> Type where 
    Stk : Stack g d -> CoTerm g d 
    MuN : (a : Ty ls rs) -> Cmd {ls=ls, rs=rs} (S g) d -> CoTerm g d

  0 Sub2 : Sub a a' d -> KNat a -> KNat a' -> KNat c -> Type 
  Sub2 s g g' d = KFin g -> Term g' d

  0 Stk2 : Stk a b b' -> KNat a -> KNat b -> KNat b' -> Type 
  Stk2 s g d d' = KFin d -> Stack g d'

  data BiEnv2 : BiEnv a a' b b' -> KNat a -> KNat a' -> KNat b -> KNat b' -> Type where 
    Env2 : {suba : IsSubNat al a'} -> {subb : IsSubNat br b'} -> {env : Sub a a' br} 
      -> {stk : Stk al b b'} 
      -> IsSubKNat suba gr g' -> IsSubKNat subb dl d' -> Sub2 env g g' dl -> Stk2 stk gr d d' 
      -> BiEnv2 (Env suba subb env stk) g g' d d' 

mutual 
  kl2 : BiEnv2 e1 x g y d -> BiEnv2 e2 g g' d d' -> BiEnv2 (kl e1 e2) x g' y d'
  kl2 (Env2 {env=sub1, suba, subb, stk=stk1} subg subd f f1) (Env2 {env=sub2, stk} subg' subd' g g1) = 
    Env2 {suba=Id, subb=Id} IdK IdK 
      (kl2v {sub1, sub2, stk = stk . acts subb} subg' subd' (g1 . actsK subd) f g) 
      (kl2c {sub = sub2 . acts suba, stk1, stk2=stk} subg' subd' (g . actsK subg) f1 g1)

  kl2v : {s1 : IsSubNat ar a'} -> {s2 : IsSubNat bl b'} -> {sub2 : Sub a a' bl} -> {stk: Stk _ _ _} -> IsSubKNat s1 gr g' -> IsSubKNat s2 dl d' 
    -> Stk2 stk gr suby d' -> Sub2 sub1 x g suby -> Sub2 sub2 g g' dl -> Sub2 (kle s1 s2 stk sub1 sub2) x g' d'
  kl2v subg subd g1 f1 f2 = \a => bindTerm (Env2 {env = sub2, stk = stk} subg subd f2 g1) (f1 a)

  kl2c : {s1 : IsSubNat ar a'} -> {s2 : IsSubNat bl b'} -> {sub : _} -> {stk2 : _} -> IsSubKNat s1 gr g' -> IsSubKNat s2 dl d' 
    -> Sub2 sub grx g' dl -> Stk2 stk1 grx y d -> Stk2 stk2 gr d d' -> Stk2 (klc s1 s2 sub stk1 stk2) g' y d' 
  kl2c subg' subd' g f1 f2 = \a => bindStack (Env2 {env = sub, stk = stk2} subg' subd' g f2) (f1 a)

  liftS : {env : Sub a a' d} -> Sub2 env ctx ctx' dl -> Sub2 env (S ctx) (S ctx') dl 
  liftS f FZ = Var FZ 
  liftS f (FS y) = bindTerm (Env2 {env = TVar, stk = TCoVar} IdK IdK (Var . FS) CoVar) (f y)

  liftSK  : Sub2 env g g' dl -> Sub2 (liftS env) (K g) (K g') dl
  liftSK f (SK x) = bindTerm (Env2 {env = TVar . FS, stk = TCoVar} (ConsRK IdK) IdK (Var . SK) CoVar) (f x)

  liftCK : Stk2 stk gr d d' -> Stk2 (liftC stk) gr (K d) (K d') 
  liftCK f (SK x) = bindStack (Env2 {env = TVar, stk = TCoVar . FS} IdK (ConsRK IdK) Var (CoVar . SK)) (f x)

  liftC : Stk2 stk g ctx ctx' -> Stk2 stk g (S ctx) (S ctx')
  liftC f FZ = CoVar FZ  
  liftC f (FS y) = bindStack (Env2 {env = TVar, stk = TCoVar} IdK IdK Var (CoVar . FS)) (f y) 

  extl2 : {bienv : BiEnv a a' b b'} -> BiEnv2 bienv g g' d d' -> BiEnv2 bienv (S g) (S g') d d'
  extl2 (Env2 {env} x y g f1) = Env2 (ConsRT x) y (liftS {env} g) f1 

  extr2 : {bienv : BiEnv a a' b b'} -> BiEnv2 bienv g g' d d' -> BiEnv2 bienv g g' (S d) (S d')
  extr2 (Env2 {stk} x y g f1) = Env2 x (ConsRT y) g (liftC {stk} f1)  

  extrk : BiEnv2 env g g' d d' -> BiEnv2 (extr env) g g' (K d) (K d')
  extrk (Env2 {stk} x y f f1) = Env2 x (ConsRK y) f (liftCK {stk} f1)
  
  bind2 : {env : BiEnv a a' b b'} -> BiEnv2 env g g' d d' -> Cmd g d -> Cmd g' d'
  bind2 {env = env} env2 (C x y) = C (bindTerm env2 x) (bindCoTerm env2 y)
  bind2 {env = env} env2 (Let c f) = bind2 (kl2 f env2) c

  bindCoTerm : {env : BiEnv a a' b b'} -> BiEnv2 env g g' d d' -> CoTerm g d -> CoTerm g' d'
  bindCoTerm {env} env2 (Stk x) = Stk $ bindStack env2 x
  bindCoTerm {env} env2 (MuN a x) = MuN (bind env a) (bind2 (extl2 env2) x)
  
  bindTerm : {env : BiEnv a a' b b'} -> BiEnv2 env g g' d d' -> Term g d -> Term g' d'
  bindTerm (Env2 subg subd f f1) (Var x) = believe_me $ f x -- TODO: terrible hack
  bindTerm {env} env2 (MatR x y z w) = MatR (bind env x) (bind env y) (bind2 (extr2 env2) z) (bind2 (extr2 env2) w)
  bindTerm {env} env2 (InN f x)     = InN (bind (extr env) f) (bind2 (extr2 env2) x) 
  bindTerm {env} env2 (RTLam f x)   = RTLam (bind (extr env) f) $ bind2 (extr2 $ extrk env2) x
  bindTerm {env} env2 (MutN a x)    = MutN (bind env a) $ bind2 (extr2 env2) x
  bindTerm {env} env2 (MatPar x y z) = MatPar (bind env x) (bind env y) (bind2 (extr2 (extr2 env2)) z)
  bindTerm {env} env2 (LamN tya tyb x) = 
    LamN (bind env tya) (bind env tyb) $ bind2 (extl2 $ extr2 env2) x 
  
  bindStack : {env : BiEnv a a' b b'} -> BiEnv2 env g g' d d' -> Stack g d -> Stack g' d'
  bindStack (Env2 subg subd f f1) (CoVar x) = believe_me $ f1 x -- TODO: terrible hack
  bindStack {env} env2 (Para x y) = Para (bindStack env2 x) (bindStack env2 y)
  bindStack {env} env2 (Fst x)    = Fst $ bindStack env2 x 
  bindStack {env} env2 (Snd x)    = Snd $ bindStack env2 x 
  bindStack {env} env2 (OutN x)   = OutN $ bindStack env2 x 
  bindStack {env} env2 Empty      = Empty
  bindStack {env} env2 (TLam a x) = TLam (bind env a) (bindStack env2 x)
  bindStack {env} env2 (AppN x y) = AppN (bindTerm env2 x) (bindStack env2 y)


reduce : Cmd g d -> Run (Cmd g d)
reduce (Let c env2)             =  Ok $ bind2 env2 c 
reduce (C t (MuN _ c))          = Ok $ Let c (?e1 t)
reduce (C (MutN _ c) (Stk s)) = Ok $ Let c (?envs s)
reduce (C (MatR _ _ c _) (Stk (Fst x)))    = Ok $ Let c ?a
reduce (C (MatR _ _ _ c) (Stk (Snd x)))    = Ok $ Let c ?b
reduce (C (MatPar _ _ c) (Stk (Para x y))) = Ok $ Let c ?cs
reduce (C (RTLam f c) (Stk (TLam a x)))    = Ok $ Let c ?d 
reduce (C (InN f c) (Stk (OutN s)))        = Ok $ Let c ?e 
reduce (C (LamN _ _ c) (Stk (AppN t s)))   = Ok $ Let c ?f
reduce _ = Stop 