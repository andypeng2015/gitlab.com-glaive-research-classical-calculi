module ExpSubst.Simple.TermSimpler

import Simple.CBV.Ty 

import Data.List.Elem
import Ctxs.SubList 
import Ctxs.Run 

--%default total

mutual 
  public export
  data Cmd : Ctx -> Ctx -> Type where 
    C : Term g a d -> CoTerm g a d -> Cmd g d
    Let : Cmd g d -> BiEnv g g' d d' -> Cmd g' d'

  public export
  data Term : Ctx -> Ty -> Ctx -> Type where
    Val  : Value g a d  -> Term g a d
    Mu   : Cmd g (a::d) -> Term g a d
    InlT : Term g a d -> Term g (Sum a b) d 

  public export
  data Value : Ctx -> Ty -> Ctx -> Type where    
    Var  : Elem a g -> Value g a d
    Pair : Value g a d -> Value g b d -> Value g (Ten a b) d
    Inl : {x, y : Ty} -> Value g x d -> Value g (Sum x y) d
    Inr : {x, y : Ty} -> Value g y d -> Value g (Sum x y) d
    Lam  : Cmd (a::g) (b::d) -> Value g (Imp a b) d
    Triv : Value g One d 

  public export
  data CoTerm : Ctx -> Ty -> Ctx -> Type where
    CoVar : Elem a d -> CoTerm g a d
    Empty : CoTerm g a d
    Mut   : Cmd (a::g) d -> CoTerm g a d
    MatP  : {x, y : Ty} -> Cmd (x::y::g) d -> CoTerm g (Ten x y) d
    MatS  : {a, b : Ty} -> Cmd (a::g) d -> Cmd (b::g) d -> CoTerm g (Sum a b) d 
    AppC  : Value g a d -> CoTerm g b d -> CoTerm g (Imp a b) d

  0 Sub : Ctx -> Ctx -> Ctx -> Type
  Sub g g' d = forall a . Elem a g -> Value g' a d 

  0 Ctx : Ctx -> Ctx -> Ctx -> Type
  Ctx g' d d' = forall a . Elem a d -> CoTerm g' a d' 

  data BiEnv : (g, g', d, d' : Ctx) -> Type where
    Env : IsSubList gr g' -> IsSubList dl d' -> Sub g g' dl -> Ctx gr d d' -> BiEnv g g' d d' 

acts : IsSubList dl d -> Elem a dl -> Elem a d
acts Id el = el 
acts (ConsR x) el = There $ acts x el 

-- Ok this works, but... I need it to work with BiEnv
exCtx : CoTerm gr x y -> Ctx gr d y -> Ctx gr (x::d) y 
exCtx m c Here = m 
exCtx m c (There z) = c z

mapBiEnvS : ({0 dl : Ctx} -> Sub g1 g2 dl -> Sub (x::g1) (x::g2) dl) -> BiEnv g1 g2 d1 d2 -> BiEnv (x::g1) (x::g2) d1 d2 
mapBiEnvS f (Env x y g f1) = Env (ConsR x) y (f g) f1  

mapBiEnvC : ({0 g : Ctx} -> Ctx g d1 d2 -> Ctx g (x::d1) (x::d2)) -> BiEnv g1 g2 d1 d2 -> BiEnv g1 g2 (x::d1) (x::d2) 
mapBiEnvC f (Env x y g f1) = Env x (ConsR y) g (f f1)  

envId : BiEnv g g d d 
envId = Env Id Id Var CoVar 

mapBiEnv2 : ({0 dl : Ctx} -> Sub g1 (x::g1) dl) -> BiEnv g1 (x::g1) dl dl 
mapBiEnv2 sub  = Env Id Id sub CoVar 

mapBiEnv2C : ({0 g : Ctx} -> Ctx g d1 (x::d1)) -> BiEnv g g d1 (x::d1)
mapBiEnv2C sub = Env Id Id Var sub 

-- i think this is not a natural transformation, it needs to interact with `d`
extBiEnvS : ({0 d : Ctx} -> Sub g1 g2 d -> Sub (x::g1) g2 d) -> BiEnv g1 g2 d1 d2 -> BiEnv (x::g1) g2 d1 d2   
extBiEnvS f (Env sg sd sub ctx) = Env sg sd (f sub) ctx 

extlv : ({0 d : Ctx} -> Value g' x d -> Sub g g' d -> Sub (x::g) g' d) 
extlv v f Here = v 
extlv v f (There x) = f x 

-- TODO: doesn't quite work...`extlv` specialises to d 
extl : Value g' a dx -> BiEnv g g' dx d' -> BiEnv (a :: g) g' dx d'
extl v b = extBiEnvS (extlv ?xl) b

mutual
  -- subx <= g, gr <= g' :- subx <= g'
  kl : BiEnv x g y d -> BiEnv g g' d d' -> BiEnv x g' y d'
  kl (Env {dl=suby, gr=subx} subg subd f f1) (Env subg' subd' g g1) = 
    Env Id Id (kl1 subg' subd' (g1 . acts subd) f g) (kl2 subg' subd' (g . acts subg) f1 g1)

  -- grx <= g, gr <= g'
  kl2 : IsSubList gr g' -> IsSubList dl d' -> Sub grx g' dl -> Ctx grx y d -> Ctx gr d d' -> Ctx g' y d' 
  kl2 subg' subd' g f1 f2 = \a => bindCoTerm (Env subg' subd' g f2) (f1 a)

  kl1 : IsSubList gr g' -> IsSubList dl d' 
    -> Ctx gr suby d' -> Sub x g suby -> Sub g g' dl -> Sub x g' d'
  kl1 subg subd g1 f1 f2 = \a => bindValue (Env subg subd f2 g1) (f1 a)
  
  liftS : Sub ctx ctx' dl -> Sub (x::ctx) (x::ctx') dl 
  liftS f Here = Var Here 
  liftS f (There y) = bindValue (mapBiEnv2 (Var . There)) (f y)

  liftC : Ctx g ctx ctx' -> Ctx g (x::ctx) (x::ctx')
  liftC f Here = CoVar Here  
  liftC f (There y) = bindCoTerm (mapBiEnv2C (CoVar . There)) (f y) 

  liftl : BiEnv ctx ctx' d d' -> BiEnv (a::ctx) (a::ctx') d d'
  liftl env = mapBiEnvS liftS env 

  liftr : BiEnv ctx ctx' d d' -> BiEnv ctx ctx' (a::d) (a::d')
  liftr env = mapBiEnvC liftC env 

  bind : BiEnv g g' d d' -> Cmd g d -> Cmd g' d' 
  bind env (C x y)   = C (bindTerm env x) (bindCoTerm env y)
  bind env (Let c f) = bind (kl f env) c 

  bindTerm : BiEnv g g' d d' -> Term g a d -> Term g' a d'
  bindTerm env (Val x) = Val $ bindValue env x 
  bindTerm env (Mu x) = Mu $ bind (liftr env) x  
  bindTerm env (InlT x) = InlT $ bindTerm env x 

  bindValue : BiEnv g g' d d' -> Value g a d -> Value g' a d'
  bindValue (Env subg subd f f1) (Var x) = believe_me $ f x -- TODO: terrible hack
  bindValue env (Pair x y) = Pair (bindValue env x) (bindValue env y)
  bindValue env (Inl x)    = Inl $ bindValue env x 
  bindValue env (Inr x)    = Inr $ bindValue env x 
  bindValue env (Lam x)    = Lam $ bind (liftl $ liftr env) x 
  bindValue env Triv = Triv

  bindCoTerm : BiEnv g g' d d' -> CoTerm g a d -> CoTerm g' a d'
  bindCoTerm (Env subg subd f f1) (CoVar x) = believe_me $ f1 x -- TODO: terrible hack
  bindCoTerm env Empty      = Empty 
  bindCoTerm env (Mut x)    = Mut $ bind (liftl env) x   
  bindCoTerm env (MatP x)   = MatP $ bind (liftl $ liftl env) x 
  bindCoTerm env (MatS x y) = MatS (bind (liftl env) x) (bind (liftl env) y)
  bindCoTerm env (AppC x y) = AppC (bindValue env x) (bindCoTerm env y) 

env1 : Value g a d -> BiEnv (a::g) g d d
env1 c = Env Id Id (\case 
  Here => c
  There t => Var t) CoVar 

env2 : Value g a d -> Value g b d -> BiEnv (a::b::g) g d d
env2 v1 v2 = Env Id Id (\case 
  Here => v1
  There Here => v2
  (There (There t)) => Var t) CoVar 

coenv1 : CoTerm g a d -> BiEnv g g (a :: d) d
coenv1 c = Env Id Id Var (\case 
  Here => c
  There t => CoVar t) 

bienv : Value g a d -> CoTerm g b d -> BiEnv (a::g) g (b::d) d 
bienv v c = Env Id Id 
  (\case 
    Here => v
    There t => Var t)
  (\case 
    Here => c
    There t => CoVar t) 

reduce : Cmd g d -> Run (Cmd g d)
reduce (C (Mu c) m)                  = Ok $ Let c (coenv1 m) 
reduce (C (Val v) (Mut c))           = Ok $ Let c (env1 v)
reduce (C (Val (Pair x y)) (MatP c)) = Ok $ Let c (env2 x y) 
reduce (C (Val (Inl x)) (MatS c _))  = Ok $ Let c (env1 x) 
reduce (C (Val (Inr x)) (MatS _ c))  = Ok $ Let c (env1 x) 
reduce (C (Val (Lam c)) (AppC l r))  = Ok $ Let c (bienv l r)
reduce (Let c e) = Ok $ bind e c
reduce _ = Stop 

stepIter : {g, d : List Ty} -> Cmd g d -> Cmd g d
stepIter = iter reduce

idCmd : {a : Ty} -> Cmd [a] [a]
idCmd = C (Val $ Var Here) (CoVar Here)

fst : {a, b : Ty} -> Cmd [Ten a b] [a]
fst = C (Val $ Var Here) (MatP $ C (Val $ Var Here) (CoVar Here))

letId : Cmd [] [Ten One One]
letId = Let fst (env1 (Pair (Pair Triv Triv) Triv))