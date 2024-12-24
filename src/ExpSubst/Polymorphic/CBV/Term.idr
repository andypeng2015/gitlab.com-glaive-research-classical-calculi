module ExpSubst.Polymorphic.CBV.Term 

import Data.Fin 
import Ctxs.SubNat 
import Ctxs.KNat
import Ctxs.KFin
import Ctxs.SubKNat
import ExpSubst.Polymorphic.CBV.Ty 
import Ctxs.Run 

mutual
  public export
  data Cmd : KNat n -> KNat m -> Type where 
    C : Term g d -> CoTerm g d -> Cmd g d
    Let : {bienv : BiEnv n n' m m'} -> Cmd g d -> BiEnv2 bienv g g' d d' -> Cmd g' d'

  public export
  data Term : KNat n -> KNat m -> Type where
    Val  : Value g d -> Term g d
    Mu   : (a : Ty n m) -> Cmd {n=n, m=m} g (S d) -> Term g d

  public export
  data Value : KNat n -> KNat m -> Type where
    Var : KFin {n} g -> Value g d
    Inl : Value g d -> Value g d
    Inr : Value g d -> Value g d
    In  : Value g d -> Value g d
    Pack  : (a : Ty n m) ---> {f : Ty (S ks)} 
      -> Value {n=n, m=m} g d -> Value {n=n, m=m} g d
    Lam : (a, b : Ty n m) -> Cmd {n=n, m=m} (S g) (S d) -> Value g d
    Triv : Value g d
    Pair : Value g d -> Value g d -> Value g d
--    FixV : (a : Ty n m) -> Cmd n (S g) m (S d) -> Value g d

  public export
  data CoTerm : KNat n -> KNat m -> Type where
    CoVar : KFin {n=m} d -> CoTerm g d
    MatS  : (x, y : Ty n m) -> Cmd {n=n, m=m}  (S g) d -> Cmd (S g) d -> CoTerm g d
    Out : (f : Ty (S n) m) -> Cmd {n=n, m=m} (S g) d -> CoTerm g d
    Unpack : (f : Ty (S n) m) -> Cmd {n=S n, m=m} (S (K g)) d -> CoTerm {n=n} g d
    Mut   : (a : Ty n m)  -> Cmd {n=n, m=m} (S g) d -> CoTerm g d
    AppC  : Value g d -> CoTerm g d -> CoTerm g d
    MatP  : (x, y : Ty n m) -> Cmd {n=n, m=m} (S (S g)) d -> CoTerm {n=n, m=m} g d
    Empty : CoTerm g d

  Sub2 : {a, a', c : Nat} -> Sub a a' d -> KNat a -> KNat a' -> KNat c -> Type 
  Sub2 s g g' d = KFin g -> Value g' d

  Stk2 : {a, b, b' : Nat} -> Stk a b b' -> KNat a -> KNat b -> KNat b' -> Type 
  Stk2 s g d d' = KFin d -> CoTerm g d'

  data BiEnv2 : BiEnv a a' b b' -> KNat a -> KNat a' -> KNat b -> KNat b' -> Type where 
    Env2 : {suba : IsSubNat al a'} -> {subb : IsSubNat br b'} -> {env : Sub a a' br} 
      -> {stk : Stk al b b'} 
      -> IsSubKNat suba gr g' -> IsSubKNat subb dl d' -> Sub2 env g g' dl -> Stk2 stk gr d d' 
      -> BiEnv2 (Env suba subb env stk) g g' d d' 

--  kl2' : BiEnv2 e1 x g y d -> BiEnv2 e2 g g' d d' -> BiEnv2 (kl e1 e2) x g' y d'
--  kl2' (Env2  {env=sub1, suba, subb, stk=stk1}  subg subd f f1) (Env2 {env=sub2, stk}  subg' subd' g g1) = 
--    Env2 {suba=Id, subb=Id} IdK IdK 
--      (bindValue  (Env2 subg' subd' g (g1 . actsK subd)) . f) 
--      (bindCoTerm (Env2 subg' subd' (g . actsK subg) g1) . f1)

mutual 
  kl2 : BiEnv2 e1 x g y d -> BiEnv2 e2 g g' d d' -> BiEnv2 (kl e1 e2) x g' y d'
  kl2 (Env2 {env=sub1, suba, subb, stk=stk1} subg subd f f1) (Env2 {env=sub2, stk} subg' subd' g g1) = 
    Env2 {suba=Id, subb=Id} IdK IdK 
      (kl2v {sub1, sub2, stk = stk . acts subb} subg' subd' (g1 . actsK subd) f g) 
      (kl2c {sub = sub2 . acts suba, stk1, stk2=stk} subg' subd' (g . actsK subg) f1 g1)

  kl2v : {s1 : IsSubNat ar a'} -> {s2 : IsSubNat bl b'} -> {sub2 : _} -> {stk: _} -> IsSubKNat s1 gr g' -> IsSubKNat s2 dl d' 
    -> Stk2 stk gr suby d' -> Sub2 sub1 x g suby -> Sub2 sub2 g g' dl -> Sub2 (kle s1 s2 stk sub1 sub2) x g' d'
  kl2v subg subd g1 f1 f2 = \a => bindValue (Env2 {env = sub2, stk = stk} subg subd f2 g1) (f1 a)

  kl2c : {s1 : IsSubNat ar a'} -> {s2 : IsSubNat bl b'} -> {sub : _} -> {stk2 : _} -> IsSubKNat s1 gr g' -> IsSubKNat s2 dl d' 
    -> Sub2 sub grx g' dl -> Stk2 stk1 grx y d -> Stk2 stk2 gr d d' -> Stk2 (klc s1 s2 sub stk1 stk2) g' y d' 
  kl2c subg' subd' g f1 f2 = \a => bindCoTerm (Env2 {env = sub, stk = stk2} subg' subd' g f2) (f1 a)

  liftS : {env : Sub a a' d} -> Sub2 env ctx ctx' dl -> Sub2 env (S ctx) (S ctx') dl 
  liftS f FZ = Var FZ 
  liftS f (FS y) = bindValue (Env2 {env = TVar, stk = TCoVar} IdK IdK (Var . FS) CoVar) (f y)

  liftSK  : Sub2 env g g' dl -> Sub2 (liftS env) (K g) (K g') dl
  liftSK f (SK x) = bindValue (Env2 {env = TVar . FS, stk = TCoVar} (ConsRK IdK) IdK (Var . SK) CoVar) (f x)

  liftC : Stk2 stk g ctx ctx' -> Stk2 stk g (S ctx) (S ctx')
  liftC f FZ = CoVar FZ  
  liftC f (FS y) = bindCoTerm (Env2 {env = TVar, stk = TCoVar} IdK IdK Var (CoVar . FS)) (f y) 

  extl2 : {bienv : BiEnv a a' b b'} -> BiEnv2 bienv g g' d d' -> BiEnv2 bienv (S g) (S g') d d'
  extl2 (Env2 {env} x y g f1) = Env2 (ConsRT x) y (liftS {env} g) f1 

  extr2 : {bienv : BiEnv a a' b b'} -> BiEnv2 bienv g g' d d' -> BiEnv2 bienv g g' (S d) (S d')
  extr2 (Env2 {stk} x y g f1) = Env2 x (ConsRT y) g (liftC {stk} f1)  

  extlk : BiEnv2 env g g' d d' -> BiEnv2 (extl env) (K g) (K g') d d'
  extlk (Env2 {env} x y f f1) = Env2 (ConsRK x) y (liftSK {env} f) f1

  bind2 : {env : BiEnv a a' b b'} -> BiEnv2 env g g' d d' -> Cmd g d -> Cmd g' d'
  bind2 {env} env2 (C x y) = C (bindTerm env2 x) (bindCoTerm env2 y)
  bind2 {env} env2 (Let c f) = bind2 (kl2 f env2) c

  bindTerm : {env : BiEnv a a' b b'} -> BiEnv2 env g g' d d' -> Term g d -> Term g' d'
  bindTerm {env} env2 (Val x) = Val $ bindValue env2 x
  bindTerm {env} env2 (Mu a x) = Mu (bind env a) (bind2 (extr2 env2) x)

  bindValue : {env : BiEnv a a' b b'} -> BiEnv2 env g g' d d' -> Value g d -> Value g' d'
  bindValue (Env2 subg subd f f1) (Var x) = believe_me $ f x -- TODO: terrible hack
  bindValue {env} env2 (Pair x y) = Pair (bindValue env2 x) (bindValue env2 y)
  bindValue {env} env2 (Inl x)    = Inl $ bindValue env2 x 
  bindValue {env} env2 (Inr x)    = Inr $ bindValue env2 x 
  bindValue {env} env2 (Lam tya tyb x) = Lam (bind env tya) (bind env tyb) $ bind2 (extl2 $ extr2 env2) x 
  bindValue {env} env2 (In x) = In $ bindValue env2 x 
  bindValue {env} env2 Triv = Triv
  bindValue {env} env2 (Pack a x) = Pack (bind env a) (bindValue env2 x)

  bindCoTerm : {env : BiEnv a a' b b'} -> BiEnv2 env g g' d d' -> CoTerm g d -> CoTerm g' d'
  bindCoTerm (Env2 subg subd f f1) (CoVar x) = believe_me $ f1 x -- TODO: terrible hack
  bindCoTerm {env} env2 (MatS x y z w) = MatS (bind env x) (bind env y) (bind2 (extl2 env2) z) (bind2 (extl2 env2) w)
  bindCoTerm {env} env2 (Out f x)      = Out (bind (extl env) f) (bind2 (extl2 env2) x) 
  bindCoTerm {env} env2 (Unpack f x)   = Unpack (bind (extl env) f) $ bind2 (extl2 $ extlk env2) x
  bindCoTerm {env} env2 (Mut a x)      = Mut (bind env a) $ bind2 (extl2 env2) x
  bindCoTerm {env} env2 (AppC x y)     = AppC (bindValue env2 x) (bindCoTerm env2 y)
  bindCoTerm {env} env2 (MatP x y z)   = MatP (bind env x) (bind env y) (bind2 (extl2 (extl2 env2)) z)
  bindCoTerm {env} env2 Empty          = Empty

idEnv2 : BiEnv2 IdEnv g g d d
idEnv2 = Env2 IdK IdK Var CoVar 

coenv1 : CoTerm g d -> BiEnv2 IdEnv g g (S d) d
coenv1 c = Env2 IdK IdK Var (\case 
  FZ => c
  FS t => CoVar t) 

env1 : Value g d -> BiEnv2 IdEnv (S g) g d d
env1 c = Env2 IdK IdK (\case 
  FZ => c
  FS t => Var t) CoVar 

envTy : (t : Ty n m) -> Value g d -> BiEnv2 (Env1 t) (S (K g)) g d d
envTy t v = Env2 IdK IdK (\case 
  FZ => v 
  FS (SK t) => Var t) CoVar 

bienv : Value g d -> CoTerm g d -> BiEnv2 IdEnv (S g) g (S d) d
bienv v c = Env2 IdK IdK 
  (\case 
    FZ => v
    FS t => Var t)
  (\case 
    FZ => c
    FS t => CoVar t) 

env2 : Value g d -> Value g d -> BiEnv2 IdEnv (S (S g)) g d d
env2 v1 v2 = Env2 IdK IdK (\case 
  FZ => v1
  FS FZ => v2
  (FS (FS t)) => Var t) CoVar 

reduce : Cmd g d -> Run (Cmd g d)
reduce (Let c env2)                      = Ok $ bind2 env2 c  
reduce (C (Mu _ c) e)                    = Ok $ Let c (coenv1 e)  
--reduce (C (Val (FixV t c)) co)           = Ok $ bisubst c (FixV t c) co 
reduce (C (Val v) (Mut _ c))             = Ok $ Let c (env1 v)
reduce (C (Val (In v)) (Out f c))        = Ok $ Let c (env1 v)
reduce (C (Val (Pack a v)) (Unpack f c)) = Ok $ Let c (envTy a v) 
reduce (C (Val (Lam a b c)) (AppC t e))  = Ok $ Let c (bienv t e) 
reduce (C (Val (Inl v)) (MatS _ _ l _))  = Ok $ Let l (env1 v)
reduce (C (Val (Inr v)) (MatS _ _ _ r))  = Ok $ Let r (env1 v)
reduce (C (Val (Pair t u)) (MatP _ _ c)) = Ok $ Let c (env2 t u) 
reduce _ = Stop

stepIter : {g, d : _} -> Cmd g d -> Cmd g d
stepIter = iter reduce

idCmd : Cmd (S Z) (S Z) 
idCmd = C (Val $ Var FZ) (CoVar FZ)

fst : Cmd (S Z) (S Z)
fst = C (Val $ Var FZ) (MatP One One $ C (Val $ Var FZ) (CoVar FZ))

letFst : Cmd Z (S Z)
letFst = Let fst (env1 (Pair (Pair Triv Triv) Triv))
