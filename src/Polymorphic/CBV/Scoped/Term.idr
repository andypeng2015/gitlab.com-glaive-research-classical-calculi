module Polymorphic.CBV.Scoped.Term 

import Ctxs.KNat
import Ctxs.KFin
import Polymorphic.CBV.Scoped.Ty
import Ctxs.Run 
import Ctxs.ThinFin 
import Ctxs.Thin2K
import Ctxs.Thin2KOp
import Data.Fin

%default total

mutual
  public export
  data Cmd : (n : Nat) -> KNat n -> (m : Nat) -> KNat m -> Type where 
    C : Term n g m d -> CoTerm n g m d -> Cmd n g m d
    Let : (ty : Ty a b) -> Value a g b d -> Cmd a (S g) b d -> Cmd a g b d
    LetRec : (ty : Ty a b) -> Value a (S g) b d -> Cmd a (S g) b d  -> Cmd a g b d

  public export
  data Term : (n : Nat) -> KNat n -> (m : Nat) -> KNat m -> Type where
    Val  : Value n g m d -> Term n g m d
    Mu   : (a : Ty n m) -> Cmd n g m (S d) -> Term n g m d

  public export
  data Value : (n : Nat) -> KNat n -> (m : Nat) -> KNat m -> Type where
    Var : KFin {n} g -> Value n g m d

    In    : Value n g m d  -> Value n g m d
    -- ^do we need f here
    Pack  : (a : Ty n m) ---> {f : Ty (S ks)} 
      -> Value n g m d  -> Value n g m d

    Lam : (a, b : Ty n m) -> Cmd n (S g) m (S d) -> Value n g m d
    Inl : Value n g m d -> Value n g m d
    Inr : Value n g m d -> Value n g m d
    Triv : Value n g m d
    Pair : Value n g m d -> Value n g m d -> Value n g m d
    FixV : (a : Ty n m) -> Cmd n (S g) m (S d) -> Value n g m d

  public export
  data CoTerm : (n : Nat) -> KNat n -> (m : Nat) -> KNat m -> Type where
    CoVar : KFin {n=m} d -> CoTerm n g m d

    Out : (f : Ty (S n) m) -> Cmd n (S g) m  d -> CoTerm n g m d
    Unpack : {n, m : Nat} -> {g : KNat n} -> {d : KNat m} 
      -> (f : Ty (S n) m) -> Cmd (S n) (S (K g)) m d -> CoTerm n g m d
    
    Mut   : (a : Ty n m)  -> Cmd n (S g) m d -> CoTerm n g m d
    AppC  : Value n g m d -> CoTerm n g m d -> CoTerm n g m d
    MatP  : (x, y : Ty n m) -> Cmd n (S (S g)) m d -> CoTerm n g m d
    MatS  : (x, y : Ty n m) -> Cmd n (S g) m d -> Cmd n (S g) m d -> CoTerm n g m d
    Empty : CoTerm n g m d

data Env2 : (a : Nat) -> KNat a -> Env a b c 
        -> (b : Nat) -> KNat b -> (c : Nat) -> KNat c -> Type where 
  NilV   : Env2 a g Nil Z Z b d 
  ConsV2 : Value a g b d -> Env2 a g env ity itrm b d -> Env2 a g env ity (S itrm) b d   
  ConsVK : (t : Ty a b) -> Env2 a g env ity itrm b d  
    -> Env2 a g (ConsV t env) (S ity) (K itrm) b d

data CoEnv2 : (a : Nat) -> KNat a -> (b : Nat) -> KNat b 
         -> CoEnv a b c -> (c : Nat) -> KNat c -> Type where 
  NilC2   : CoEnv2 a g Z Z NilC b d 
  ConsC2  : CoTerm a g b d -> CoEnv2 a g ity itrm env b d -> CoEnv2 a g ity (S itrm) env b d   
  ConsCK  : (t : Ty a b) -> CoEnv2 a g ity itrm env b d  
    -> CoEnv2 a g (S ity) (K itrm) (ConsC t env) b d 

data IsSubKNat : {a, b : Nat} -> IsSubNat a b -> KNat a -> KNat b -> Type where
  IdK    :                        IsSubKNat         Id  l      l
  ConsRT : IsSubKNat s    l  m -> IsSubKNat        s  l  (S m)
  ConsRK : IsSubKNat s    l  m -> IsSubKNat        (ConsR s)  l  (K m)

data BiEnv2 : (a', a, b, b' : Nat) -> BiEnv a' a b b' -> KNat a' -> KNat a -> KNat b -> KNat b' -> Type where 
  InEnv2 : {al : Nat} -> {gl : KNat al} -> {dr : KNat br} -> {0 coenv : CoEnv al b b'} 
        -> {auto suba : IsSubNat al a'}       -> {auto subb : IsSubNat br b'} 
        -> {auto subg : IsSubKNat suba gl g'} -> {auto subd : IsSubKNat subb dr d'}
        -> Env2 a' g' env a g br dr -> CoEnv2 al gl b d coenv b' d' 
        -> BiEnv2 a' a b b' (InEnv {subd=subb} env coenv) g' g d d'

subVar : (env : Env a' a b') -> Env2 a' g' env a g b' d' -> KFin g -> Value a' g' b' d'
subVar e (ConsV2 x y) FZ = x 
subVar e (ConsV2 y z) (FS x) = subVar e z x 
subVar (ConsV t env) (ConsVK t y) (SK x) = subVar env y x 

mutual 
  rename : {a', a, b, b' : Nat} -> {g' : KNat a'} -> {g : KNat a} 
            -> {d : KNat b} -> {d' : KNat b'} -> (t : Thin a' a) -> (t' : Op Thin b b') 
        -> Thin2 g' t g -> Thin2Op d t' d' -> Cmd a g b d -> Cmd a' g' b' d' 
  rename t t' t2 t2' (C x y) = C (renTerm t t' t2 t2' x) (renCoTerm t t' t2 t2' y)
  rename t t' t2 t2' (Let ty v c) = Let (renTy t t' ty) (renValue t t' t2 t2' v) (rename t t' (KeepT t2) t2' c)
  rename t t' t2 t2' (LetRec ty v c) = ?x00 --Let (renTy t t' ty) (renValue t t' t2 t2' v) (rename t t' (KeepT t2) t2' c)

  renTerm : {a', a, b, b' : Nat} -> {g' : KNat a'} -> {g : KNat a} 
            -> {d : KNat b} -> {d' : KNat b'} -> (t : Thin a' a) -> (t' : Op Thin b b') 
        -> Thin2 g' t g -> Thin2Op d t' d' -> Term a g b d -> Term a' g' b' d' 
  renTerm t t' t2 t2' (Val x) = Val $ renValue t t' t2 t2' x 
  renTerm t t' t2 t2' (Mu x y) = Mu (renTy t t' x) (rename t t' t2 (KeepT t2') y)

  renCoTerm : {a', a, b, b' : Nat} -> {g' : KNat a'} -> {g : KNat a} 
            -> {d : KNat b} -> {d' : KNat b'} ->  (t : Thin a' a) -> (t' : Op Thin b b') 
        -> Thin2 g' t g -> Thin2Op d t' d' -> CoTerm a g b d -> CoTerm a' g' b' d' 
  renCoTerm t t' tht thc (CoVar x)      = CoVar $ renVar t' thc x  
  renCoTerm t t' tht thc Empty          = Empty 
  renCoTerm t t' tht thc (Mut a x)      = Mut (renTy t t' a) $ rename t t' (KeepT tht) thc x  
  renCoTerm t t' tht thc (MatP a b x)   = MatP (renTy t t' a) (renTy t t' b) $ rename t t' (KeepT (KeepT tht)) thc x 
  renCoTerm t t' tht thc (MatS a b x y) = MatS (renTy t t' a) (renTy t t' b) (rename t t' (KeepT tht) thc x) (rename t t' (KeepT tht) thc y) 
  renCoTerm t t' tht thc (AppC x y)     = AppC (renValue t t' tht thc x) (renCoTerm t t' tht thc y)
  renCoTerm t t' t2 t2' (Out f x)       = Out (renTy (Keep t) t' f) (rename t t' (KeepT t2) t2' x) 
  renCoTerm t t' t2 t2' (Unpack f x)    = Unpack (renTy (Keep t) t' f) $ rename (Keep t) t' (KeepT $ KeepK t2) t2' x

  renValue : {a', a, b, b' : Nat} -> {g' : KNat a'} -> {g : KNat a} 
            -> {d : KNat b} -> {d' : KNat b'} -> (t : Thin a' a) -> (t' : Op Thin b b') 
        -> Thin2 g' t g -> Thin2Op d t' d' -> Value a g b d -> Value a' g' b' d' 
  renValue t t' tht thc (Var x)     = Var $ renVar t tht x  
  renValue t t' tht thc (Pair x y)  = Pair (renValue t t' tht thc x) (renValue t t' tht thc y) 
  renValue t t' tht thc (Inl x)     = Inl $ renValue t t' tht thc x
  renValue t t' tht thc (Inr x)     = Inr $ renValue t t' tht thc x 
  renValue t t' tht thc (Lam a b x) = Lam (renTy t t' a) (renTy t t' b) $ rename t t' (KeepT tht) (KeepT thc) x
  renValue t t' t2 t2' Triv         = Triv
  renValue t t' t2 t2' (In x)       = In $ renValue t t' t2 t2' x
  renValue t t' t2 t2' (Pack x y)   = Pack (renTy t t' x) (renValue t t' t2 t2' y)
  renValue t t' t2 t2' (FixV x y)   = FixV (renTy t t' x) (rename t t' (KeepT t2) (KeepT t2') y)

--outCovar : (env : CoEnv gl b b') -> CoEnv2 gl gl b d env b' d' -> IsSubKNat dr d' -> KFin d -> CoTerm a' g' b' d'
      
rightAct2 : {d, g, g' : Nat} -> {env : Env g h d} -> {th : Thin g' g} ->  {d2 : KNat d} -> {g2' : KNat g'} -> {g2 : KNat g} 
        -> Env2 g g2 env h h2 d d2 -> Thin2 g2' th g2 -> Env2 g' g2' (rightAct env th) h h2 d d2 
rightAct2 NilV th2           = NilV
rightAct2 (ConsV2 tr s) th2  = ConsV2 (renValue th idThin th2 idThin2Op tr)  (rightAct2 s th2) --(renTerm t b tr)
rightAct2 (ConsVK ty s) th2  = ConsVK (renTy th idThin ty)  (rightAct2 s th2)

rightActOp2 : {g, sig, d' : Nat} -> {g2 : KNat g} -> {d2' : KNat d'} -> {sig2 : KNat sig} 
          -> {env : CoEnv g d d'} -> {th : Op Thin d' sig} 
          -> CoEnv2 g g2 d d2 env d' d2' -> Thin2Op d2' th sig2 
          -> CoEnv2 g g2 d d2 (rightActOp env th) sig sig2
rightActOp2 NilC2 th = NilC2 
rightActOp2 (ConsC2 v s) th2 = ConsC2 (renCoTerm idThin th idThin2 th2 v) (rightActOp2 s th2)
rightActOp2 (ConsCK v s) th2 = ConsCK (renTy idThin th v) (rightActOp2 s th2)

dropS2 : {a, c : Nat} -> {env : Env a a' c} -> {g : KNat a} -> {d : KNat c} 
      -> Env2 a g env a' g' c d -> Env2 a (S g) env a' g' c d
dropS2 e = rewrite sym (idEq env) in  rightAct2 e wk2   

keepS : {a, c : Nat} -> {env : Env a a' c} -> {g : KNat a} -> {d : KNat c} 
      -> Env2 a g env a' g' c d -> Env2 a (S g) env a' (S g') c d
keepS env2 = ConsV2 (Var FZ) (dropS2 env2) 

dropK : {a, a', b : Nat} -> {g : KNat a} -> {g' : KNat a'} -> {d : KNat b} -> {env : Env a a' b} 
      -> Env2 a g env a' g' b d -> Env2 (S a) (K g) (dropS env) a' g' b d
dropK s = rightAct2 s wk2K

keepSK : {a, a', b : Nat} -> {g' : KNat a'} -> {d : KNat b} -> {env : Env a a' b} -> {g : KNat a} 
          -> Env2 a g env a' g' b d -> Env2 (S a) (K g) (exl env) (S a') (K g') b d
keepSK env = ConsVK (TVar $ FZ) (dropK env) 

extl2 : {a, a', b, b' : Nat} -> {g' : KNat a'} -> {g : KNat a} -> {d : KNat b} 
    -> {d' : KNat b'} -> {env : BiEnv a' a b b'} 
  -> BiEnv2 a' a b b' env g' g d d' -> BiEnv2 a' a b b' env (S g') (S g) d d'
extl2 (InEnv2 sub stk) = InEnv2 (keepS sub) stk 

extlk : {a', a, b, b' : Nat} -> {g' : KNat a'} -> {g : KNat a} -> {d : KNat b} -> {d' : KNat b'} 
    -> {env : BiEnv a' a b b'} -> BiEnv2 a' a b b' env g' g d d' -> BiEnv2 (S a') (S a) b b' (extl env) (K g') (K g) d d'
extlk (InEnv2 x y) = InEnv2 (keepSK x) y 

dropC2 : {a, b' : Nat} -> {g : KNat a} -> {d' : KNat b'} -> {env : CoEnv a b b'} -> CoEnv2 a g b d env b' d' -> CoEnv2 a g b d env b' (S d')
dropC2 co = rewrite sym (idEqOp env) in rightActOp2 co wk2Op 

keepC : {a, b' : Nat} -> {g : KNat a} -> {d' : KNat b'} -> {env : CoEnv a b b'} -> CoEnv2 a g b d env b' d' -> CoEnv2 a g b (S d) env b' (S d') 
keepC subs =  ConsC2 (CoVar FZ) (dropC2 subs) 

extr2 : {a, b' : Nat} -> {g : KNat a} -> {d' : KNat b'} -> {env : BiEnv a' a b b'} -> BiEnv2 a' a b b' env g' g d d' -> BiEnv2 a' a b b' env g' g (S d) (S d')
extr2 (InEnv2 sube subc) = InEnv2 sube (keepC subc) 

subToTh2Op : {br : Nat} -> {dr : KNat br} -> {subb : IsSubNat br b} -> IsSubKNat subb dr d' -> Thin2Op dr (subToTh subb) d'
subToTh2Op IdK        = idThin2Op
subToTh2Op (ConsRT x) = DropT $ subToTh2Op x 
subToTh2Op (ConsRK x) = DropK $ subToTh2Op x

subToTh2 : {al : Nat} -> {gl : KNat al} -> {suba : IsSubNat al a} -> IsSubKNat suba gl g' -> Thin2 g' (subToTh suba) gl
subToTh2 IdK = idThin2
subToTh2 (ConsRT x) = DropT $ subToTh2 x
subToTh2 (ConsRK x) = DropK $ subToTh2 x

subVar' : {a', b, b' : Nat} -> {g' : KNat a'} -> {d : KNat b} -> {d' : KNat b'} -> {env : BiEnv a' a b b'} 
      -> BiEnv2 a' a b b' env g' g d d' -> KFin g -> Value a' g' b' d'
subVar' (InEnv2 {subb, subd} (ConsV2 x e) y) FZ = renValue idThin (subToTh subb) idThin2 (subToTh2Op subd) x  
subVar' (InEnv2 (ConsV2 x e) y) (FS z) = subVar' (InEnv2 e y) z 
subVar' (InEnv2 (ConsVK t e) y) (SK z) = subVar' (InEnv2 e y) z 
subVar' (InEnv2 (ConsVK _ _) _) xl = ?ugh -- TODO: shouldn't be partial

outCoVar : {a', b, b' : Nat} -> {g' : KNat a'} -> {d : KNat b} -> {d' : KNat b'} -> {env : BiEnv a' a b b'} 
      -> BiEnv2 a' a b b' env g' g d d' -> KFin d -> CoTerm a' g' b' d'
outCoVar (InEnv2 {suba, subg} l (ConsC2 c e)) FZ = renCoTerm (subToTh suba) idThin (subToTh2 subg) idThin2Op c 
outCoVar (InEnv2 l (ConsC2 c e)) (FS x) = outCoVar (InEnv2 l e) x 
outCoVar (InEnv2 l (ConsCK c e)) (SK x) = outCoVar (InEnv2 l e) x 

mutual
  subst : {a', a, b, b' : Nat} -> {g' : KNat a'} -> {g : KNat a} -> {d : KNat b} 
        -> {d' : KNat b'} -> (env : BiEnv a' a b b') -> BiEnv2 a' a b b' env g' g d d' -> Cmd a g b d -> Cmd a' g' b' d'
  subst env env2 (C x y) = C (substTerm env env2 x) (substCoTerm env env2 y) 
  subst env env2 (Let ty v c) = Let (substTy env ty) (substValue env env2 v) (subst env (extl2 env2) c)
  subst env env2 (LetRec ty v c) = ?xxxx --Let (substTy env ty) (substValue env env2 v) (subst env (extl2 env2) c)

  substTerm : {a', a, b, b' : Nat} -> {g' : KNat a'} -> {g : KNat a} -> {d : KNat b} 
        -> {d' : KNat b'} -> (env : BiEnv a' a b b') 
        -> BiEnv2 a' a b b' env g' g d d' -> Term a g b d -> Term a' g' b' d'
  substTerm env env2 (Val x)  = Val $ substValue env env2 x 
  substTerm env env2 (Mu x y) = Mu (substTy env x) $ subst env (extr2 env2) y 

  substValue : {a', a, b, b' : Nat} -> {g' : KNat a'} -> {g : KNat a} 
            -> {d : KNat b} -> {d' : KNat b'} -> (env : BiEnv a' a b b') -> BiEnv2 a' a b b' env g' g d d' -> Value a g b d -> Value a' g' b' d'
  substValue env sub (Var v)      = subVar' sub v  
  substValue env sub (In x)       = In $ substValue env sub x 
  substValue env sub (Pack a x)   = Pack (substTy env a) (substValue env sub x) 
  substValue env sub (Lam a b x)  = Lam (substTy env a) (substTy env b) (subst env (extl2 $ extr2 sub) x) 
  substValue env sub (Inl x)      = Inl $ substValue env sub x  
  substValue env sub (Inr x)      = Inr $ substValue env sub x  
  substValue env sub Triv         = Triv 
  substValue env sub (Pair x y)   = Pair (substValue env sub x) (substValue env sub y) 
  substValue env sub (FixV ty v)  = FixV (substTy env ty) (subst env (extl2 $ extr2 sub) v)

  substCoTerm : {a', a, b, b' : Nat} -> {g' : KNat a'} -> {g : KNat a} 
            -> {d : KNat b} -> {d' : KNat b'} -> (env : BiEnv a' a b b') -> BiEnv2 a' a b b' env g' g d d' -> CoTerm a g b d -> CoTerm a' g' b' d'
  substCoTerm env sub  (CoVar v)     = outCoVar sub v 
  substCoTerm env sub (Out f x)      = Out (substTy (extl env) f) (subst env (extl2 sub) x) 
  substCoTerm env sub (Unpack f x)   = Unpack (substTy (extl env) f) $ subst (extl env) (extl2 $ extlk sub) x
  substCoTerm env sub (Mut a x)      = Mut (substTy env a) (subst env (extl2 sub) x) 
  substCoTerm env sub (AppC x y)     = AppC (substValue env sub x) (substCoTerm env sub y) 
  substCoTerm env sub (MatP x y z)   = MatP (substTy env x) (substTy env y) (subst env (extl2 $ extl2 sub) z) 
  substCoTerm env sub (MatS x y z w) = MatS (substTy env x) (substTy env y) (subst env (extl2 sub) z) (subst env (extl2 sub) w)
  substCoTerm env sub Empty = Empty

public export
idEnv2 : {a, c : Nat} -> {g : KNat a} -> {d : KNat c} -> Env2 a g Ty.idSub a g c d
idEnv2 {g = Z} = NilV
idEnv2 {g = (S x)} = believe_me $ keepS {a=a, c=c, g=x, d=d} idEnv2 
idEnv2 {g = (K x)} = believe_me $ keepSK {b=c, g=x, d=d} $ idEnv2 


public export
idCoEnv2 : {a, b : Nat} -> {g : KNat a} -> {d : KNat b} -> CoEnv2 a g b d Ty.idCoSub b d
idCoEnv2 {d = Z} = NilC2 
idCoEnv2 {d = (S x)} = keepC $ idCoEnv2  
idCoEnv2 {d = (K x)} = ?id2_2 

public export
subst1 : {a, b : Nat} -> {g : KNat a} -> {d : KNat b} 
      -> Cmd a (S g) b d -> Value a g b d -> Cmd a g b d
subst1 inThis this 
  = subst idBiSub (InEnv2 {subg=IdK, subd=IdK} (ConsV2 this idEnv2) idCoEnv2) inThis 

public export
subst2 : {a, b : Nat} -> {g : KNat a} -> {d : KNat b} 
      -> Cmd a (S (S g)) b d -> Value a g b d -> Value a g b d -> Cmd a g b d
subst2 inThis this1 this2 = subst idBiSub 
  (InEnv2 {subg=IdK, subd=IdK} (ConsV2 this1 (ConsV2 this2 idEnv2)) idCoEnv2) inThis

public export
cosubst1 : {a, b : Nat} -> {g : KNat a} -> {d : KNat b} 
        -> Cmd a g b (S d) -> CoTerm a g b d -> Cmd a g b d
cosubst1 inThis this = 
  subst idBiSub (InEnv2 {subg=IdK, subd=IdK} idEnv2 (ConsC2 this idCoEnv2)) inThis

public export
subCmdTy1 : {a, b : Nat} -> {g : KNat a} -> {d : KNat b} 
        -> Cmd (S a) (S (K g)) b d -> Ty a b -> Value a g b d -> Cmd a g b d
subCmdTy1 inThis ty term = subst (InEnv (ConsV ty idSub) idCoSub) (InEnv2 {subg=IdK, subd=IdK} (ConsV2 term (ConsVK ty idEnv2)) idCoEnv2) inThis

public export
bisubst : {a, b : Nat} -> {g : KNat a} -> {d : KNat b} 
        -> Cmd a (S g) b (S d) -> Value a g b d -> CoTerm a g b d -> Cmd a g b d
bisubst inThis this1 this2 = subst idBiSub (InEnv2 {subg=IdK, subd=IdK} (ConsV2 this1 idEnv2) (ConsC2 this2 idCoEnv2))  inThis 

public export
reduce : {a, b : Nat} -> {g : KNat a} -> {d : KNat b} -> Cmd a g b d -> Run2 (Cmd a g b d) (Value a g b d)
reduce (Let t a c)                       = Ok2 $ subst1 c a  
reduce (C (Mu a c) e)                    = Ok2 $ cosubst1 c e  
reduce (C (Val (FixV t c)) co)           = Ok2 $ bisubst c (FixV t c) co 
reduce (C (Val v) (Mut x c))             = Ok2 $ subst1 c v 
reduce (C (Val (In x)) (Out f c))        = Ok2 $ subst1 c x
reduce (C (Val (Pack a v)) (Unpack f c)) = Ok2 $ subCmdTy1 c a v 
reduce (C (Val (Lam a b c)) (AppC t e))  = Ok2 $ bisubst c t e 
reduce (C (Val (Inl x)) (MatS _ _ l _))  = Ok2 $ subst1 l x
reduce (C (Val (Inr x)) (MatS _ _ _ r))  = Ok2 $ subst1 r x
reduce (C (Val (Pair t u)) (MatP _ _ c)) = Ok2 $ subst2 c t u 
reduce (C (Val v) (CoVar FZ)) = Done v
reduce _ = Stop2

partial public export
run :  {a, b : Nat} -> {g : KNat a} -> {d : KNat b} -> Cmd a g b d -> Either (Cmd a g b d) (Value a g b d) 
run x = iter3 reduce x


