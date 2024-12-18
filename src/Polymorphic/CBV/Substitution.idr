module Polymorphic.CBV.Substitution

import Ctxs.KNat
import Ctxs.KFin
import Polymorphic.CBV.Ty
import Ctxs.Run 
import Ctxs.ThinNat 
import Ctxs.Thin2K
import Ctxs.Thin2KOp
import Data.Fin
import Ctxs.SubNat 
import Ctxs.SubKNat
import Polymorphic.CBV.Term 
import Polymorphic.CBV.Renaming
import Polymorphic.CBV.Environment

mutual
  public export
  subst : {a', a, b, b' : Nat} -> {g' : KNat a'} -> {g : KNat a} -> {d : KNat b} 
        -> {d' : KNat b'} -> (env : BiEnv a' a b b') -> BiEnv2 a' a b b' env g' g d d' -> Cmd a g b d -> Cmd a' g' b' d'
  subst env env2 (C x y) = C (substTerm env env2 x) (substCoTerm env env2 y) 
  subst env env2 (Let ty v c) = Let (substTy env ty) (substValue env env2 v) (subst env (extl2 env2) c)
  subst env env2 (LetRec ty v c) = ?xxxx --Let (substTy env ty) (substValue env env2 v) (subst env (extl2 env2) c)

  public export
  substTerm : {a', a, b, b' : Nat} -> {g' : KNat a'} -> {g : KNat a} -> {d : KNat b} 
        -> {d' : KNat b'} -> (env : BiEnv a' a b b') 
        -> BiEnv2 a' a b b' env g' g d d' -> Term a g b d -> Term a' g' b' d'
  substTerm env env2 (Val x)  = Val $ substValue env env2 x 
  substTerm env env2 (Mu x y) = Mu (substTy env x) $ subst env (extr2 env2) y 

  public export
  substValue : {a', a, b, b' : Nat} -> {g' : KNat a'} -> {g : KNat a} 
            -> {d : KNat b} -> {d' : KNat b'} -> (env : BiEnv a' a b b') -> BiEnv2 a' a b b' env g' g d d' -> Value a g b d -> Value a' g' b' d'
  substValue env sub (Var v)      = subVarBi sub v  
  substValue env sub (In x)       = In $ substValue env sub x 
  substValue env sub (Pack a x)   = Pack (substTy env a) (substValue env sub x) 
  substValue env sub (Lam a b x)  = Lam (substTy env a) (substTy env b) (subst env (extl2 $ extr2 sub) x) 
  substValue env sub (Inl x)      = Inl $ substValue env sub x  
  substValue env sub (Inr x)      = Inr $ substValue env sub x  
  substValue env sub Triv         = Triv 
  substValue env sub (Pair x y)   = Pair (substValue env sub x) (substValue env sub y) 
  substValue env sub (FixV ty v)  = FixV (substTy env ty) (subst env (extl2 $ extr2 sub) v)

  public export
  substCoTerm : {a', a, b, b' : Nat} -> {g' : KNat a'} -> {g : KNat a} 
            -> {d : KNat b} -> {d' : KNat b'} -> (env : BiEnv a' a b b') -> BiEnv2 a' a b b' env g' g d d' -> CoTerm a g b d -> CoTerm a' g' b' d'
  substCoTerm env sub  (CoVar v)     = subCoVarBi sub v 
  substCoTerm env sub (Out f x)      = Out (substTy (extl env) f) (subst env (extl2 sub) x) 
  substCoTerm env sub (Unpack f x)   = Unpack (substTy (extl env) f) $ subst (extl env) (extl2 $ extlk sub) x
  substCoTerm env sub (Mut a x)      = Mut (substTy env a) (subst env (extl2 sub) x) 
  substCoTerm env sub (AppC x y)     = AppC (substValue env sub x) (substCoTerm env sub y) 
  substCoTerm env sub (MatP x y z)   = MatP (substTy env x) (substTy env y) (subst env (extl2 $ extl2 sub) z) 
  substCoTerm env sub (MatS x y z w) = MatS (substTy env x) (substTy env y) (subst env (extl2 sub) z) (subst env (extl2 sub) w)
  substCoTerm env sub Empty = Empty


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
