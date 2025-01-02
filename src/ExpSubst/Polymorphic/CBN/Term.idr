module ExpSubst.Polymorphic.CBN.Term 

import Data.List.Elem
import Ctxs.SubList
import Ctxs.Ctx1 
import Ctxs.Run 
import ExpSubst.Polymorphic.CBN.Ty 

%hide Data.List1.infixr.(:::)
public export
Ctx : Ctx -> Type 
Ctx = Ctx1 Name

mutual
  public export
  data Cmd : Ctx ls -> Ctx rs -> Type where
    C : Term g d -> CoTerm g d -> Cmd g d
    Let : {bienv : BiEnv ls ls' rs rs'} -> Cmd g d -> BiEnv2 bienv g g' d d' -> Cmd g' d'

  public export
  data Term : Ctx ls -> Ctx rs -> Type where 
    Var : {s : String} -> Elem1 {ks} s g -> Term {ls=ks} g d
    MutN  : (s : String) ->  (a : Ty ls rs) -> Cmd {ls=ls, rs=rs} g (s :: d) -> Term g d
    MatR  : (s1, s2 : String) -> (a, b : Ty ls rs) -> Cmd {ls=ls, rs=rs} g (s1 :: d) -> Cmd  g (s2 :: d) -> Term g d  
    MatPar : (s1, s2 : String) -> (a, b : Ty ls rs) -> Cmd {ls=ls, rs=rs} g (s1 :: s2 :: d) -> Term  g d
    RTLam  : (sf, k : String) -> (f : Ty ls (k :: rs))
      -> Cmd {ls=ls, rs= k :: rs} g (sf :: k ::: d) -> Term g d    
    In : {k : String} -> (sf : String) -> (f : Ty ls (k :: rs)) -> Cmd {ls=ls, rs=rs} g (sf :: d) -> Term g d 
    LamN : (sa, sb : String) -> (a : Ty ls rs) -> (b : Ty ls rs)  
      -> Cmd {ls=ls, rs=rs} (sa :: g) (sb :: d) -> Term g d

  public export
  data Stack : Ctx ls -> Ctx rs -> Type where 
    CoVar : {s : String} -> Elem1 {ks} s d -> Stack {rs=ks} g d
    Empty : Stack g d
    Fst : Stack g d -> Stack g d 
    Snd : Stack g d -> Stack g d 
    Para : Stack g d -> Stack g d -> Stack g d
    TLam : (a : Ty ls rs) ->  
      Stack {ls=ls, rs=rs} g d  -> Stack g d
    Out : Stack g d -> Stack g d
    AppC : Term g d -> Stack g d -> Stack g d

{- Nary Times
  Proj : {0 types : Vect (S n) (Pair String Ty)}
      -> (  rec   : Razor g (TyRecord types))
      -> (  label : String)
      -> (  idx   : Elem (label, type) types)
                 -> Razor g type
-}
  public export
  data CoTerm : Ctx ls -> Ctx rs -> Type where 
    Stk : Stack g d -> CoTerm g d 
    MuN : (s : String) -> (a : Ty ls rs) -> Cmd {ls=ls, rs=rs} (s :: g) d -> CoTerm g d

  0 Sub2 : Sub a a' d -> Ctx a -> Ctx a' -> Ctx c -> Type 
  Sub2 s g g' d = {s : String} -> Elem1 s g -> Term g' d

  0 Stk2 : Stk a b b' -> Ctx a -> Ctx b -> Ctx b' -> Type 
  Stk2 s g d d' = {s : String} -> Elem1 s d -> Stack g d'

  data BiEnv2 : BiEnv a a' b b' -> Ctx a -> Ctx a' -> Ctx b -> Ctx b' -> Type where 
    Env2 : {al : Ctx} -> {gr : Ctx al} -> {suba : IsSubList al a'} -> {subb : IsSubList br b'} -> {env : Sub a a' br} 
      -> {stk : Stk al b b'} 
      -> IsSubCtx1 suba gr g' -> IsSubCtx1 subb dl d' -> Sub2 env g g' dl -> Stk2 stk gr d d' 
      -> BiEnv2 (Env suba subb env stk) g g' d d' 

mutual 
  kl2 : {a'' : Ctx} -> {g' : Ctx a''} -> {e1 : BiEnv a a' b b'} -> {e2 : BiEnv a' a'' b' b''} -> BiEnv2 e1 x g y d -> BiEnv2 e2 g g' d d' -> BiEnv2 (kl e1 e2) x g' y d'
  kl2 (Env2 {env=sub1, suba, subb, stk=stk1} subg subd f f1) (Env2 {env=sub2, stk} subg' subd' g g1) = 
    Env2 {suba=Id, subb=Id} Id Id 
      (kl2v {sub1, sub2, stk = stk . acts subb} subg' subd' (g1 . actsK subd) f g) 
      (kl2c {sub = sub2 . acts suba, stk1, stk2=stk} subg' subd' (g . actsK subg) f1 g1)

  kl2v : {a' : Ctx} -> {g' : Ctx a'} -> {ar : Ctx} -> {gr : Ctx ar} -> {s1 : IsSubList ar a'} -> {s2 : IsSubList bl b'} -> {sub1 : Sub _ _ _} -> {sub2 : Sub a a' bl} -> {stk: Stk _ _ _} -> IsSubCtx1 s1 gr g' -> IsSubCtx1 s2 dl d' 
    -> Stk2 stk gr suby d' -> Sub2 sub1 x g suby -> Sub2 sub2 g g' dl -> Sub2 (kle s1 s2 stk sub1 sub2) x g' d'
  kl2v subg subd g1 f1 f2 = \a => bindTerm (Env2 {env = sub2, stk = stk} subg subd f2 g1) (f1 a)

  kl2c : {a' : Ctx} -> {g' : Ctx a'} -> {ar : Ctx} -> {gr : Ctx ar} -> {s1 : IsSubList ar a'} -> {s2 : IsSubList bl b'} -> {sub : Sub _ _ _} -> {stk1 : Stk _ _ _} -> {stk2 : Stk _ _ _} -> IsSubCtx1 s1 gr g' -> IsSubCtx1 s2 dl d' 
    -> Sub2 sub grx g' dl -> Stk2 stk1 grx y d -> Stk2 stk2 gr d d' -> Stk2 (klc s1 s2 sub stk1 stk2) g' y d' 
  kl2c subg' subd' g f1 f2 = \a => bindStack (Env2 {env = sub, stk = stk2} subg' subd' g f2) (f1 a)

  liftS : {a' : Ctx} -> {ctx' : Ctx a'} -> {n : String} -> {env : Sub a a' d} -> Sub2 env ctx ctx' dl -> Sub2 env (n :: ctx) (n :: ctx') dl 
  liftS f Here = Var Here 
  liftS f (There y) = bindTerm (Env2 {env = TVar, stk = TCoVar} Id Id (Var . There) CoVar) (f y)

  liftSK  : {a' : Ctx} -> {g' : Ctx a'} -> {k : String} -> {env : Sub a a' d} -> Sub2 env g g' dl -> Sub2 (liftS env) (k ::: g) (k ::: g') dl
  liftSK f (ThereK x) = bindTerm (Env2 {env = TVar . There, stk = TCoVar} (ConsK Id) Id (Var . ThereK) CoVar) (f x)

  liftCK :  {a : Ctx} -> {g : Ctx a} ->  {k : String} -> {stk : Stk a b b'} -> Stk2 stk g d d' -> Stk2 (liftC stk) g (k ::: d) (k ::: d') 
  liftCK f (ThereK x) = bindStack (Env2 {env = TVar, stk = TCoVar . There} Id (ConsK Id) Var (CoVar . ThereK)) (f x)

  liftC : {a : Ctx} -> {g : Ctx a} -> {n : String} -> {stk : Stk a b b'} -> Stk2 stk g ctx ctx' -> Stk2 stk g (n :: ctx) (n :: ctx')
  liftC f Here = CoVar Here  
  liftC f (There y) = bindStack (Env2 {env = TVar, stk = TCoVar} Id Id Var (CoVar . There)) (f y) 

  extl2 : {a' : Ctx} -> {g' : Ctx a'} -> {n : String} -> {bienv : BiEnv a a' b b'} -> BiEnv2 bienv g g' d d' -> BiEnv2 bienv (n :: g) (n :: g') d d'
  extl2 (Env2 {env} x y g f1) = Env2 (Cons x) y (liftS {env} g) f1 

  extr2 : {n : String} -> BiEnv2 bienv g g' d d' -> BiEnv2 bienv g g' (n :: d) (n :: d')
  extr2 (Env2 {stk} x y g f1) = Env2 x (Cons y) g (liftC {stk} f1)  

  extrk : {k : String} -> BiEnv2 env g g' d d' -> BiEnv2 (extr env) g g' (k ::: d) (k ::: d')
  extrk (Env2 {stk} x y f f1) = Env2 x (ConsK y) f (liftCK {stk} f1)
  
  bind2 : {a' : Ctx} -> {g' : Ctx a'} -> {env : BiEnv a a' b b'} -> BiEnv2 env g g' d d' -> Cmd g d -> Cmd g' d'
  bind2 {env = env} env2 (C x y) = C (bindTerm env2 x) (bindCoTerm env2 y)
  bind2 {env = env} env2 (Let c f) = bind2 (kl2 f env2) c

  bindCoTerm : {a' : Ctx} -> {g' : Ctx a'} -> {env : BiEnv a a' b b'} -> BiEnv2 env g g' d d' -> CoTerm g d -> CoTerm g' d'
  bindCoTerm {env} env2 (Stk x) = Stk $ bindStack env2 x
  bindCoTerm {env} env2 (MuN s a x) = MuN s (bind env a) (bind2 (extl2 env2) x)
  
  bindTerm : {a' : Ctx} -> {g' : Ctx a'} -> {env : BiEnv a a' b b'} -> BiEnv2 env g g' d d' -> Term g d -> Term g' d'
  bindTerm (Env2 subg subd f f1) (Var x) = believe_me $ f x -- TODO: terrible hack
  bindTerm {env} env2 (MatR sx sy x y z w)   = MatR sx sy (bind env x) (bind env y) (bind2 (extr2 env2) z) (bind2 (extr2 env2) w)
  bindTerm {env} env2 (In sf f x)            = In sf (bind (extr env) f) (bind2 (extr2 env2) x) 
  bindTerm {env} env2 (RTLam sf sk f x)      = RTLam sf sk (bind (extr env) f) $ bind2 (extr2 $ extrk env2) x
  bindTerm {env} env2 (MutN s a x)           = MutN s (bind env a) $ bind2 (extr2 env2) x
  bindTerm {env} env2 (MatPar sx sy x y z)   = MatPar sx sy (bind env x) (bind env y) (bind2 (extr2 (extr2 env2)) z)
  bindTerm {env} env2 (LamN sa sb tya tyb x) = 
    LamN sa sb (bind env tya) (bind env tyb) $ bind2 (extl2 $ extr2 env2) x 
  
  bindStack : {a' : Ctx} -> {g' : Ctx a'} -> {env : BiEnv a a' b b'} -> BiEnv2 env g g' d d' -> Stack g d -> Stack g' d'
  bindStack (Env2 subg subd f f1) (CoVar x) = believe_me $ f1 x -- TODO: terrible hack
  bindStack {env} env2 (Para x y) = Para (bindStack env2 x) (bindStack env2 y)
  bindStack {env} env2 (Fst x)    = Fst $ bindStack env2 x 
  bindStack {env} env2 (Snd x)    = Snd $ bindStack env2 x 
  bindStack {env} env2 (Out x)    = Out $ bindStack env2 x 
  bindStack {env} env2 Empty      = Empty
  bindStack {env} env2 (TLam a x) = TLam (bind env a) (bindStack env2 x)
  bindStack {env} env2 (AppC x y) = AppC (bindTerm env2 x) (bindStack env2 y)

public export
env1 : {a : Ctx} -> {g : Ctx a} -> Stack g d -> BiEnv2 IdEnv g g (s :: d) d
env1 c = Env2 Id Id Var (\case 
  Here => c
  There t => CoVar t)  

public export
env2 : {a : Ctx} -> {g : Ctx a} -> Stack g d -> Stack g d -> BiEnv2 IdEnv g g (s1 :: (s2 :: d)) d
env2 v1 v2 = Env2 Id Id Var (\case 
  Here => v1
  There Here => v2
  (There (There t)) => CoVar t) 

public export
envTy : {a : Ctx} -> {g : Ctx a} -> (t : Ty a b) -> Stack g d -> BiEnv2 (Env1 t) g g (s :: (k ::: d)) d
envTy t s = Env2 Id Id Var (\case 
  Here => s 
  There (ThereK t) => CoVar t)

public export
coenv1 : {a : Ctx} -> {g : Ctx a} ->  Term g d -> BiEnv2 IdEnv (s :: g) g d d
coenv1 c = Env2 Id Id (\case 
  Here => c
  There t => Var t) CoVar 

public export
bienv : {a : Ctx} -> {g : Ctx a} -> Term g d -> Stack g d -> BiEnv2 IdEnv (s1 :: g) g (s2 :: d) d
bienv v c = Env2 Id Id 
  (\case 
    Here => v
    There t => Var t)
  (\case 
    Here => c
    There t => CoVar t) 

public export
reduce : {a : Ctx} -> {g : Ctx a} -> Cmd g d -> Run (Cmd g d)
reduce (Let c env2)                            = Ok $ bind2 env2 c 
reduce (C t (MuN _ _ c))                       = Ok $ Let c (coenv1 t)
reduce (C (MutN _ _ c) (Stk s))                = Ok $ Let c (env1 s)
reduce (C (MatR _ _ _ _ c _) (Stk (Fst x)))    = Ok $ Let c (env1 x)
reduce (C (MatR _ _ _ _ _ c) (Stk (Snd x)))    = Ok $ Let c (env1 x)
reduce (C (MatPar _ _ _ _ c) (Stk (Para x y))) = Ok $ Let c (env2 x y)
reduce (C (RTLam _ _ f c) (Stk (TLam a x)))    = Ok $ Let c (envTy a x) 
reduce (C (In _ f c) (Stk (Out s)))            = Ok $ Let c (env1 s) 
reduce (C (LamN _ _ _ _ c) (Stk (AppC t s)))   = Ok $ Let c (bienv t s)
reduce _ = Stop 