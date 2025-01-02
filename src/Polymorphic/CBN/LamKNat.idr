import Ctxs.KNat 
import Ctxs.KFin
import Data.Fin 
import Ctxs.ThinNat 
import Ctxs.Thin2K
import Polymorphic.CBN.Ty 
import Decidable.Equality

export infixr 5 ~>

data Term : (n : Nat) -> KNat n -> Type where
  Var   : KFin x            -> Term a x 
  Lam   : Ty a              -> Term a (S x) -> Term a x 
  App   : Term a x          -> Term a x     -> Term a x
  TLam  : Term (S a) (K x)  -> Term a x
  TApp  : Term a x          -> Ty a         -> Term a x 
  In    : Ty (S m)          -> Term m n     -> Term m n
  Out   : Ty (S m)          -> Term m n     -> Term m n
  Init  : Term m n
  Inr   : Term m n          -> Term m n 
  Inl   : Term m n          -> Term m n 
--  Let2  : Term (S a) (K x)  -> Ty a -> Term a x

renTerm : (t : Thin m n) -> Thin2 x t y -> Term n y -> Term m x 
renTerm t th (Var z)    = Var $ renVar t th z 
renTerm t th (Lam z w)  = Lam (renameTy t z) $ renTerm t (KeepT th) w
renTerm t th (App z w)  = App (renTerm t th z) (renTerm t th w) 
renTerm t th (TLam z)   = TLam $ renTerm (Keep t) (KeepK th) z 
renTerm t th (TApp z w) = TApp (renTerm t th z) (renameTy t w) 
renTerm t th (In z w)   = In  (renameTy (Keep t) z) (renTerm t th w) 
renTerm t th (Out z w)  = Out (renameTy (Keep t) z) (renTerm t th w) 
renTerm t th Init       = Init 
renTerm t th (Inr z)    = Inr $ renTerm t th z 
renTerm t th (Inl z)    = Inl $ renTerm t th z 

data Env2 : KNat n -> Env n m -> KNat m -> Type where 
  NilV   : Env2 g env Z 
  ConsV  : {0 g : KNat n} -> {0 g' : KNat m} 
        -> Env2 g env g' -> Term n g -> Env2 g env (S g') 
  ConsV2 : Env2 g env g' -> (t : Ty n) 
    -> Env2 g (env :: t) (K g')

subVar : (e : Env n m) -> Env2 g e d -> KFin {n=m} d -> Term n g  
subVar e1 (ConsV s t) FZ = t 
subVar e1 (ConsV s t) (FS y) = subVar e1 s y 
subVar (env :: ty) (ConsV2 s ty) (SK y) = subVar env s y  

rightAct2 : {e : Env d s} -> {t : Thin g d} 
  -> Env2 d' e s' -> Thin2 g' t d' -> Env2 g' (rightAct e t) s' 
rightAct2 NilV y = NilV
rightAct2 (ConsV s tr) b  = ConsV (rightAct2 s b) (renTerm t b tr)
rightAct2 (ConsV2 s ty) b = ConsV2 (rightAct2 s b) (renameTy t ty)

dropS : {n : Nat} -> {g : KNat n} -> {s : Env n m} -> Env2 g s d -> Env2 (S g) s d 
dropS e = rewrite sym (idEq s) in rightAct2 e wk2 

dropK : {n : Nat} -> {g : _} ->  {s : Env n m} -> Env2 g s d -> Env2 (K g) (dropS s) d
dropK s = rightAct2 s wk2K 

keepS :  {n : Nat} -> {x : KNat n} -> {s : Env n m} -> Env2 x s y -> Env2 (S x) s (S y)
keepS z = ConsV (dropS z) (Var FZ)

keepSK : {n : Nat} -> {x : KNat n} -> {s : Env n m} -> Env2 x s y -> Env2 (K x) (keepS s) (K y)
keepSK z = ConsV2 (dropK z) (TVar FZ)

idSub2 : {n : Nat} -> {x : KNat n} -> Env2 x Ty.idSub x
idSub2 {x = Z} = NilV
idSub2 {x = (S x)} = keepS idSub2 
idSub2 {x = (K x)} = keepSK idSub2 

substTerm : {m : Nat} -> {x : KNat m} -> (s : Env m n) -> Env2 x s y -> Term n y -> Term m x 
substTerm s s' (Var w)    = subVar s s' w
substTerm s s' (Lam z w)  = Lam (substTy s z) $ substTerm s (keepS s') w
substTerm s s' (App w v)  = App (substTerm s s' w) (substTerm s s' v)
substTerm s s' (TLam w)   = TLam $ substTerm (keepS s) (keepSK s') w 
substTerm s s' (TApp z w) = TApp (substTerm s s' z) (substTy s w)
substTerm s s' (In z w)   = In  (substTy (keepS s) z) (substTerm s s' w)
substTerm s s' (Out z w)  = Out (substTy (keepS s) z) (substTerm s s' w)
substTerm s s' Init       = Init
substTerm s s' (Inr w)    = Inr $ substTerm s s' w
substTerm s s' (Inl w)    = Inl $ substTerm s s' w 

subTerm1 : {a : _} -> {x : KNat a} -> Term a (S x) -> Term a x -> Term a x
subTerm1 inThis this = substTerm idSub (ConsV idSub2 this) inThis

subTermTy1 : {a : Nat} -> {x : KNat a} -> Term (S a) (K x) -> Ty a -> Term a x
subTermTy1 inThis this = substTerm (idSub :: this) (ConsV2 idSub2 this) inThis


