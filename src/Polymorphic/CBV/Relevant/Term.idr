module Polymorphic.CBV.Relevant.Term

import Ctxs.KNat
import Ctxs.KFin
import Polymorphic.CBV.Relevant.Ty
import Ctxs.Run 

data Cover2 : (g : KNat m) -> (d : KNat n) -> (f : KNat l) -> Type where
  Done2   :                Cover2      Z       Z       Z
  Left2   : Cover2 k l m -> Cover2 (S k)       l  (S m)
  Right2  : Cover2 k l m -> Cover2       k  (S l) (S m)
  Both2 : Cover2 k l m -> Cover2 (S k) (S l) (S m)

mutual
  public export
  data Cmd : (n, m : Nat) -> KNat n -> KNat m -> Type where 
    C : Term n m g d -> CoTerm n m g d -> Cmd n m g d

  public export
  data Term : (n, m : Nat) -> KNat n -> KNat m -> Type where
    Val  : Value n m g d -> Term n m g d
    Mu   : (a : Ty n) -> Cmd n m g (S d) -> Term n m g d

  public export
  data Value : (n, m : Nat) -> KNat n -> KNat m -> Type where
    Var : Value 0 0 (S Z) Z

    In    : Value n m g d  -> Value n m g d
    -- ^do we need f here
    Pack  : (a : Ty n) ---> {f : Ty (S ks)} 
      -> Value n m g d  -> Value n m g d

    Lam : (a, b : Ty n) -> Cmd n m (S g) (S d) -> Value n m g d
    Inl : Value n m g d -> Value n m g d
    Inr : Value n m g d -> Value n m g d
    Triv : Value n m g d
    Pair : Value n m g d -> Value n m g d -> Value n m g d

--    TLam : (b : Ty (S n)) -> Cmd (S n) (S (K g)) (K d)  -> Value n g d

  public export
  data CoTerm : (n, m : Nat) -> KNat n -> KNat m -> Type where
    CoVar : CoTerm 0 0 Z (S Z)
    Out : (f : Ty (S n)) -> Cmd n m (S g) d -> CoTerm n m g d
    Unpack : {n, m : Nat} -> {g : KNat n} -> {d : KNat m} 
      -> (f : Ty (S n)) -> Cmd (S n) m (S (K g)) d -> CoTerm n m g d

    Mut   : (a : Ty n) -> Cmd n m (S g) d -> CoTerm n m g d
    AppC  : Value n m g d -> CoTerm n m g d -> CoTerm n m g d
    MatP  : (x, y : Ty n) -> Cmd n m (S (S g)) d -> CoTerm n m g d
    MatS  : (x, y : Ty n) -> Cmd n m (S g) d -> Cmd n m (S g) d -> CoTerm n m g d

-- TODO: Second env needs to be a primitive co-env
data BiEnv : KNat n' -> Env n' n -> KNat n -> KNat m -> Env m' m -> KNat m' -> Type where 
  NilB   : BiEnv Z Nil Z Z Nil Z 
  ConsBV : {n', n, m, m' : Nat} -> {env : Env n' n} -> {stk : Env m' m} 
    -> {g' : KNat n'} -> {g : KNat n} -> {d : KNat m} -> {d' : KNat m'} 
    -> Value n' m g' d -> Cover2 g1' g2' g' 
    -> BiEnv g' env g d stk d' -> BiEnv g' env (S g) d stk d'

  ConsBC : {n', n, m, m' : Nat} ->  {g' : KNat n'} -> {g : KNat n} -> {d : KNat m} -> {d' : KNat m'} 
    -> {env : Env n' n} -> {stk : Env m' m} 
    -> CoTerm n m' g d' 
    -> BiEnv g' env g d stk d' -> BiEnv g' env g (S d) stk d' 

  ConsBV2 : (ty : Ty n) ->  BiEnv g env g' d' stk d -> BiEnv g (cons ty env) (K g') d' stk d
  ConsBC2 : (ty : Ty n) ->  BiEnv g env g' d' stk d -> BiEnv g env g' (K d') (cons ty stk) d

extl : {n', n, m, m' : Nat} -> {g' : KNat n'} -> {g : KNat n} 
    -> {d : KNat m} -> {d' : KNat m'} -> {env : Env n' n} -> {stk : Env m' m} 
    -> BiEnv g' env g d stk d' -> BiEnv (S g') env (S g) d stk d'
extl sub = let v = ConsBV Var ?sls ?ss in ?x000 
--extl sub = ConsBV Var ?xls --(Right idLeft) sub 

idEnv2 : {n, m : Nat} -> {g : KNat n} -> {d : KNat m} 
  -> BiEnv g (Ty.idSub {g=n}) g d (Ty.idSub {g=m}) d
idEnv2 {g = Z, d = Z} = NilB
idEnv2 {g = (S x), d} = extl idEnv2   
idEnv2 {g = (K x), d} = ?s_rhss_2
idEnv2 {g, d} = ?s_rhss_2ss

extr : BiEnv g' env g d stk d' -> BiEnv g' env g (S d) stk (S d')
extr bs = ?sos 

extkr : BiEnv g' env g d stk d' -> BiEnv (S (K g')) (ext env) (S (K g)) d stk d'
extkr bs = ?slsl

mutual
  subst : {n, m, n', m' : Nat} ->  {g : KNat n} ->  {g' : KNat n'} -> {d : KNat m} 
      -> {d' : KNat m'} -> {env : Env n' n} -> {stk : Env m' m} 
      -> BiEnv g' env g d stk d' -> Cmd n m g d -> Cmd n' m' g' d'
  subst sub (C x y) = C (substTerm sub x) (substCoTerm sub y) 

  substTerm : {n, m, n', m' : Nat} ->  {g : KNat n} ->  {g' : KNat n'} -> {d : KNat m} 
      -> {d' : KNat m'} -> {env : Env n' n} -> {stk : Env m' m} 
      -> BiEnv g' env g d stk d' -> Term n m g d -> Term n' m' g' d' 
  substTerm sub (Val y) = Val $ substValue sub y
  substTerm sub (Mu a y) = Mu (substTy env a) (subst (extr sub) y)

  substValue : {n, n', m, m' : Nat} ->   {g : KNat n} ->  {g' : KNat n'} -> {d : KNat m} 
      -> {d' : KNat m'} ->  {env : Env n' n} -> {stk : Env m' m} 
      -> BiEnv g' env g d stk d' -> Value n m g d -> Value n' m' g' d' 
  substValue (ConsBV c x y) Var = ?what_8 
  substValue sub (In x)       = In $ substValue sub x 
  substValue sub (Pack a x)   = Pack (substTy env a) (substValue sub x) 
  substValue sub (Lam a b x)  = Lam (substTy env a) (substTy env b) (subst (extl $ extr sub) x) 
  substValue sub (Inl x)      = Inl $ substValue sub x  
  substValue sub (Inr x)      = Inr $ substValue sub x  
  substValue sub Triv         = Triv 
  substValue sub (Pair x y)   = Pair (substValue sub x) (substValue sub y) 
   

  substCoTerm : {n, n', m, m' : Nat} ->  {g : KNat n} ->  {g' : KNat n'} -> {d : KNat m} 
      -> {d' : KNat m'} -> {env : Env n' n} -> {stk : Env m' m} 
      -> BiEnv g' env g d stk d' -> CoTerm n m g d -> CoTerm n' m' g' d' 
  substCoTerm sub CoVar       = ?whatsss_0 
  substCoTerm sub (Out f x)      = Out (substTy (ext env) f) (subst (extl sub) x) 
  substCoTerm sub (Unpack f x)   = Unpack (substTy (ext env) f) (subst (extkr sub) x) 
  substCoTerm sub (Mut a x)      = Mut (substTy env a) (subst (extl sub) x) 
  substCoTerm sub (AppC x y)     = AppC (substValue sub x) (substCoTerm sub y) 
  substCoTerm sub (MatP x y z)   = MatP (substTy env x) (substTy env y) (subst (extl $ extl sub) z) 
  substCoTerm sub (MatS x y z w) = MatS (substTy env x) (substTy env y) (subst (extl sub) z) (subst (extl sub) w)

subst1 : {n, m : Nat} ->  {g : KNat n} -> {d : KNat m} 
    -> Cmd n m (S g) d -> Value n m g d -> Cmd n m g d
subst1 inThis this = subst (ConsBV {stk=idSub, env=idSub} this ?c idEnv2) inThis 

subst2 : {n, m : Nat} ->  {g : KNat n} -> {d : KNat m}  
      -> Cmd n m (S (S g)) d -> Value n m g d -> Value n m g d -> Cmd n m g d
subst2 inThis this1 this2 = 
  subst 
    (ConsBV this1 ?sl (ConsBV this2 ?cos idEnv2)) inThis


cosubst1 : {n, m : Nat} ->  {g : KNat n} -> {d : KNat m} 
      -> Cmd n m g (S d) -> CoTerm n m g d -> Cmd n m g d
cosubst1 inThis this = subst (ConsBC this idEnv2) inThis 

bisubst : {n, m : Nat} ->  {g : KNat n} -> {d : KNat m} 
      -> Cmd n m (S g) (S d) -> Value n m g d -> CoTerm n m g d -> Cmd n m g d
bisubst inThis thisv thisc = subst (ConsBC ?xls (ConsBV thisv ?covss idEnv2)) inThis 

-- Does this need weakening too?
subCmdTy1 : {n, m : Nat} ->  {g : KNat n} -> {d : KNat m} -> Cmd (S n) m (S (K g)) d -> Ty n -> Value n m g d -> Cmd n m g d
subCmdTy1 inThis ty this = subst {env=cons ty idSub} (ConsBV this ?cov3 (ConsBV2 ty  idEnv2)) inThis

--subCmdTy1 :  {n : Nat} -> {g, d : KNat n} -> Cmd (S n) (S (K g)) (K d) -> Ty n -> Value n g d -> Cmd n g d
--subCmdTy1 inThis ty v = subst (idSub :: ty) (ConsV (ConsV2 ty idSub2) v) (ConsC2 ty idCoSub2) inThis

-- TODO: replace wkVL and wkVR with subst2 and bisubst
reduce : {n, m : Nat} -> {g : KNat n} -> {d : KNat m} -> Cmd n m g d -> Run (Cmd n m g d)
reduce (C (Mu a c) e)             = Ok $ cosubst1 c e  
reduce (C (Val v) (Mut x c))      = Ok $ subst1 c v 
reduce (C (Val (In x)) (Out f c)) = Ok $ subst1 c x
reduce (C (Val (Pack a v)) (Unpack f c)) = Ok $ subCmdTy1 c a v 
reduce (C (Val (Lam a b c)) (AppC t e)) = Ok $ bisubst c t e 
reduce (C (Val (Inl x)) (MatS _ _ l _))  = Ok $ subst1 l x
reduce (C (Val (Inr x)) (MatS _ _ _ r))  = Ok $ subst1 r x
reduce (C (Val (Pair t u)) (MatP _ _ c)) = Ok $ subst2  c t u 
reduce _ = Stop 


