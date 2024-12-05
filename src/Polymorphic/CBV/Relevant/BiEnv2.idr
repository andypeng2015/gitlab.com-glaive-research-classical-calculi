import Polymorphic.CBV.Relevant.Ty
import Ctxs.KNat
import Polymorphic.CBV.Relevant.Term
import Polymorphic.CBV.Relevant.Cover 
import Polymorphic.CBV.Relevant.Cover2 
import Ctxs.Run 

namespace Relevant 
  data Env : Nat -> Nat -> Nat -> Nat -> Type where
    Nil    : Env Z Z Z Z
    ConsL  : Ty g1' -> Cover g1' g2' g' -> Env g2' g d d' -> Env g' (S g) d d' 
    ConsR  : Ty d1' -> Cover d1' d2' d' -> Env g' g d d2' -> Env g' g (S d) d'

  extl : {n', n, m, m' : Nat} -> Env n' n m m' -> Env (S n') (S n) m m' 
  extl sub = ConsL TVar (Left idRight) sub

  extr : {n', n, m, m' : Nat} -> Env n' n m m' -> Env n' n (S m) (S m') 
  extr sub = ConsR TVar (Left idRight) sub

  idEnv : {g, d : Nat} -> Env g g d d
  idEnv {g = 0} {d = 0} = Nil
  idEnv {g = 0} {d = (S k)} = extr idEnv 
  idEnv {g = (S k)} {d = d} = extl idEnv 

  data BiEnv : KNat n' -> KNat n -> Env n' n m m' -> KNat m -> KNat m' -> Type where 
    Nil2   : BiEnv Z Z Nil Z Z 
    ConsV  : Value  n' m' g1' d1'  -> Cover2 g1' g2' g' -> Cover2 d1' d2' d' 
          -> BiEnv g2' g env d d2' -> BiEnv g' (S g) env d d'  
    ConsC  : CoTerm n' m' g1' d1'  -> Cover2 g1' g2' g' -> Cover2 d1' d2' d' 
          -> BiEnv g2' g env d d2' -> BiEnv g' g env (S d) d'

  idRight2 : {g : KNat n} -> Cover2 Z g g
  idRight2 = ?idRight2_rhs

  extl2 : {g' : KNat n'} -> {d' : KNat m'} -> BiEnv g' g env d  d' -> BiEnv (S g') (S g) env d d'
  extl2 sub = ConsV Var (Left2 idRight2) idRight2 sub

  extr2 : {g' : KNat n'} -> {d' : KNat m'} -> BiEnv g' g env d  d' -> BiEnv g' g env (S d) (S d')
  extr2 sub = ConsC CoVar idRight2 (Left2 idRight2) sub

  extkl : BiEnv g' g env d d' -> BiEnv (K g') (K g) (extl env) d d'
  extkl x = ?extkl_rhs
  
  extkr : BiEnv g' g env d d' -> BiEnv g' g (extr env) (K d) (K d')
  extkr x = ?extkr_rhs
  
  idEnv2 : {n, m : Nat} -> {g : KNat n} -> {d : KNat m} 
    -> BiEnv g g (idEnv{g=n, d=m}) d d
  idEnv2 {g = Z} {d = Z} = Nil2 
  idEnv2 {g = Z} {d = (S x)} = extr2 idEnv2
  idEnv2 {g = Z} {d = (K x)} = extkr idEnv2
  idEnv2 {g = (S x)} {d = d} = extl2 idEnv2 
  idEnv2 {g = (K x)} {d = d} = extkl idEnv2 


  prjl : {g, d : KNat 0} -> Cover2 g Z d -> g = d
  prjl x = ?prjl_rhs

  subTy : Env n' n m m' -> Ty n -> Ty n'
  subTy x y = ?subTy_rhs

  outVar : BiEnv g' (S Z) env Z d' -> Value n' m' g' d'
  outVar (ConsV x c1 c2 Nil2) = ?xl --rewrite (prjl c2) in rewrite (sym $ prjl c2) in x

  outCovar : BiEnv g' Z env (S Z) d' -> CoTerm n' m' g' d'
  outCovar (ConsC x y z Nil2) = ?outCovar_rhs_1

  mutual
    subst : {n', n, m, m' : Nat} -> {env : Env n' n m m'} -> {g' : KNat n'} -> {g : KNat n} 
            -> {d : KNat m} -> {d' : KNat m'} -> BiEnv g' g env d d' -> Cmd n m g d -> Cmd n' m' g' d'
    subst sub (C x y) = C (substTerm sub x) (substCoTerm sub y) 

    substTerm : {n', n, m, m' : Nat} -> {env : Env n' n m m'} -> {g' : KNat n'} -> {g : KNat n} 
            -> {d : KNat m} -> {d' : KNat m'} -> BiEnv g' g env d d' ->  Term n m g d -> Term n' m' g' d' 
    substTerm sub (Val y) = Val $ substValue sub y
    substTerm sub (Mu a y) = Mu (subTy env a) 
      (subst (extr2 sub) y)

    substValue : {n', n, m, m' : Nat} -> {env : Env n' n m m'} -> {g' : KNat n'} -> {g : KNat n} 
            -> {d : KNat m} -> {d' : KNat m'} -> BiEnv g' g env d d' ->  Value n m g d -> Value n' m' g' d' 
    substValue sub Var          = outVar sub 
    substValue sub (In x)       = In $ substValue sub x 
    substValue sub (Pack a x)   = Pack (subTy env a) (substValue sub x) 
    substValue sub (Lam a b x)  = Lam (subTy env a) (subTy env b) (subst (extl2 $ extr2 sub) x) 
    substValue sub (Inl x)      = Inl $ substValue sub x  
    substValue sub (Inr x)      = Inr $ substValue sub x  
    substValue sub Triv         = Triv 
    substValue sub (Pair x y)   = Pair (substValue sub x) (substValue sub y) 

    substCoTerm : {n', n, m, m' : Nat} -> {env : Env n' n m m'} -> {g' : KNat n'} -> {g : KNat n} 
            -> {d : KNat m} -> {d' : KNat m'} -> BiEnv g' g env d d' ->  CoTerm n m g d -> CoTerm n' m' g' d' 
    substCoTerm sub CoVar          = outCovar sub 
    substCoTerm sub (Out f x)      = Out (subTy (extl env) f) (subst (extl2 sub) x) 
    substCoTerm sub (Unpack f x)   = Unpack (subTy (extl env) f) (subst (extl2 $ extkl sub) x) 
    substCoTerm sub (Mut a x)      = Mut (subTy env a) (subst (extl2 sub) x) 
    substCoTerm sub (AppC x y)     = AppC (substValue sub x) (substCoTerm sub y) 
    substCoTerm sub (MatP x y z)   = MatP (subTy env x) (subTy env y) (subst (extl2 $ extl2 sub) z) 
    substCoTerm sub (MatS x y z w) = MatS (subTy env x) (subTy env y) (subst (extl2 sub) z) (subst (extl2 sub) w)

  cosubst1 : Cmd n m g (S d) -> CoTerm n m g d -> Cmd n m g d
  cosubst1 x y = ?cosubst1_rhs
  
  subst1 : Cmd n m (S g) d -> Value n m g d -> Cmd n m g d
  subst1 x y = ?subst1_rhs
  
  subCmdTy1 : Cmd (S n) m (S (K g)) d -> Ty n -> Value n m g d -> Cmd n m g d
  subCmdTy1 x y z = ?subCmdTy1_rhs
  
  bisubst : Cmd n m (S g) (S d) -> Value n m g d -> CoTerm n m g d -> Cmd n m g d
  bisubst x y z = ?bisubst_rhs
  
  subst2 : Cmd n m (S (S g)) d -> Value n m g d -> Value n m g d -> Cmd n m g d
  subst2 x y z = ?subst2_rhs

  reduce : {n, m : Nat} -> {g : KNat n} -> {d : KNat m} -> Cmd n m g d -> Run (Cmd n m g d)
  reduce (C (Mu a c) e)                    = Ok $ cosubst1 c e  
  reduce (C (Val v) (Mut x c))             = Ok $ subst1 c v 
  reduce (C (Val (In x)) (Out f c))        = Ok $ subst1 c x
  reduce (C (Val (Pack a v)) (Unpack f c)) = Ok $ subCmdTy1 c a v 
  reduce (C (Val (Lam a b c)) (AppC t e))  = Ok $ bisubst c t e 
  reduce (C (Val (Inl x)) (MatS _ _ l _))  = Ok $ subst1 l x
  reduce (C (Val (Inr x)) (MatS _ _ _ r))  = Ok $ subst1 r x
  reduce (C (Val (Pair t u)) (MatP _ _ c)) = Ok $ subst2  c t u 
  reduce _ = Stop 

namespace Cartesian 
  data Env : Nat -> Nat -> Nat -> Nat -> Type where
    Nil    : Env Z Z Z Z
    ConsL   : Ty g' -> Env g' g d d' -> Env g' (S g) d d' 
    ConsR   : Ty d' -> Env g' g d d' -> Env g' g (S d) d'

  data BiEnv : KNat n' -> KNat n -> Env n' n m m' -> KNat m -> KNat m' -> Type where 
    NilB   : BiEnv Z Z Nil Z Z 
    ConsV : Value n' m' g' d'  -> BiEnv g' g env d d' -> BiEnv g' (S g) env d d'  
    ConsC : CoTerm n' m' g' d' -> BiEnv g' g env d d' -> BiEnv g' g env (S d) d'

