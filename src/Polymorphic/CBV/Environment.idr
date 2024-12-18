module Polymorphic.CBV.Environment

import Ctxs.KNat
import Ctxs.KFin
import Ctxs.SubNat
import Ctxs.SubKNat

import Polymorphic.CBV.Ty
import Ctxs.Run 
import Ctxs.ThinNat 
import Ctxs.Thin2K
import Ctxs.Thin2KOp
import Data.Fin
import Polymorphic.CBV.Term 
import Polymorphic.CBV.Renaming

public export
data Env2 : (a : Nat) -> KNat a -> Env a b c 
        -> (b : Nat) -> KNat b -> (c : Nat) -> KNat c -> Type where 
  NilV   : Env2 a g Nil Z Z b d 
  ConsV2 : Value a g b d -> Env2 a g env ity itrm b d -> Env2 a g env ity (S itrm) b d   
  ConsVK : (t : Ty a b) -> Env2 a g env ity itrm b d  
    -> Env2 a g (ConsV t env) (S ity) (K itrm) b d

public export
subVar : (env : Env a' a b') -> Env2 a' g' env a g b' d' -> KFin g -> Value a' g' b' d'
subVar e (ConsV2 x y) FZ = x 
subVar e (ConsV2 y z) (FS x) = subVar e z x 
subVar (ConsV t env) (ConsVK t y) (SK x) = subVar env y x 

public export
rightAct2 : {d, g, g' : Nat} -> {env : Env g h d} -> {th : Thin g' g} ->  {d2 : KNat d} -> {g2' : KNat g'} -> {g2 : KNat g} 
        -> Env2 g g2 env h h2 d d2 -> Thin2 g2' th g2 -> Env2 g' g2' (rightAct env th) h h2 d d2 
rightAct2 NilV th2           = NilV
rightAct2 (ConsV2 tr s) th2  = ConsV2 (renValue th idThin th2 idThin2Op tr)  (rightAct2 s th2) --(renTerm t b tr)
rightAct2 (ConsVK ty s) th2  = ConsVK (renTy th idThin ty)  (rightAct2 s th2)

public export
dropS2 : {a, c : Nat} -> {env : Env a a' c} -> {g : KNat a} -> {d : KNat c} 
      -> Env2 a g env a' g' c d -> Env2 a (S g) env a' g' c d
dropS2 e = rewrite sym (idEq env) in rightAct2 e wk2   

public export
dropK : {a, a', b : Nat} -> {g : KNat a} -> {g' : KNat a'} -> {d : KNat b} -> {env : Env a a' b} 
      -> Env2 a g env a' g' b d -> Env2 (S a) (K g) (dropS env) a' g' b d
dropK s = rightAct2 s wk2K

public export
keepS : {a, c : Nat} -> {env : Env a a' c} -> {g : KNat a} -> {d : KNat c} 
      -> Env2 a g env a' g' c d -> Env2 a (S g) env a' (S g') c d
keepS env2 = ConsV2 (Var FZ) (dropS2 env2) 

public export
keepSK : {a, a', b : Nat} -> {g' : KNat a'} -> {d : KNat b} -> {env : Env a a' b} -> {g : KNat a} 
          -> Env2 a g env a' g' b d -> Env2 (S a) (K g) (exl env) (S a') (K g') b d
keepSK env = ConsVK (TVar $ FZ) (dropK env) 

public export
idEnv2 : {a, c : Nat} -> {g : KNat a} -> {d : KNat c} -> Env2 a g Ty.idSub a g c d
idEnv2 {g = Z} = NilV
idEnv2 {g = (S x)} = believe_me $ keepS {a=a, c=c, g=x, d=d} idEnv2 
idEnv2 {g = (K x)} = believe_me $ keepSK {b=c, g=x, d=d} $ idEnv2 

public export
data CoEnv2 : (a : Nat) -> KNat a -> (b : Nat) -> KNat b 
         -> CoEnv a b c -> (c : Nat) -> KNat c -> Type where 
  NilC2   : CoEnv2 a g Z Z NilC b d 
  ConsC2  : CoTerm a g b d -> CoEnv2 a g ity itrm env b d -> CoEnv2 a g ity (S itrm) env b d   
  ConsCK  : (t : Ty a b) -> CoEnv2 a g ity itrm env b d  
    -> CoEnv2 a g (S ity) (K itrm) (ConsC t env) b d 

--outCovar : (env : CoEnv gl b b') -> CoEnv2 gl gl b d env b' d' -> IsSubKNat dr d' -> KFin d -> CoTerm a' g' b' d'

public export
rightActOp2 : {g, sig, d' : Nat} -> {g2 : KNat g} -> {d2' : KNat d'} -> {sig2 : KNat sig} 
          -> {env : CoEnv g d d'} -> {th : Op Thin d' sig} 
          -> CoEnv2 g g2 d d2 env d' d2' -> Thin2Op d2' th sig2 
          -> CoEnv2 g g2 d d2 (rightActOp env th) sig sig2
rightActOp2 NilC2 th = NilC2 
rightActOp2 (ConsC2 v s) th2 = ConsC2 (renCoTerm idThin th idThin2 th2 v) (rightActOp2 s th2)
rightActOp2 (ConsCK v s) th2 = ConsCK (renTy idThin th v) (rightActOp2 s th2)

public export
dropC2 : {a, b' : Nat} -> {g : KNat a} -> {d' : KNat b'} -> {env : CoEnv a b b'} -> CoEnv2 a g b d env b' d' -> CoEnv2 a g b d env b' (S d')
dropC2 co = rewrite sym (idEqOp env) in rightActOp2 co wk2Op 

public export
keepC : {a, b' : Nat} -> {g : KNat a} -> {d' : KNat b'} -> {env : CoEnv a b b'} -> CoEnv2 a g b d env b' d' -> CoEnv2 a g b (S d) env b' (S d') 
keepC subs =  ConsC2 (CoVar FZ) (dropC2 subs) 

public export
idCoEnv2 : {a, b : Nat} -> {g : KNat a} -> {d : KNat b} -> CoEnv2 a g b d Ty.idCoSub b d
idCoEnv2 {d = Z} = NilC2 
idCoEnv2 {d = (S x)} = keepC $ idCoEnv2  
idCoEnv2 {d = (K x)} = ?id2_2 

public export
data BiEnv2 : (a', a, b, b' : Nat) -> BiEnv a' a b b' -> KNat a' -> KNat a -> KNat b -> KNat b' -> Type where 
  InEnv2 : {al : Nat} -> {gl : KNat al} -> {dr : KNat br} -> {0 coenv : CoEnv al b b'} 
        -> {auto suba : IsSubNat al a'}       -> {auto subb : IsSubNat br b'} 
        -> {auto subg : IsSubKNat suba gl g'} -> {auto subd : IsSubKNat subb dr d'}
        -> Env2 a' g' env a g br dr -> CoEnv2 al gl b d coenv b' d' 
        -> BiEnv2 a' a b b' (InEnv {subd=subb} env coenv) g' g d d'

public export
extl2 : {a, a', b, b' : Nat} -> {g' : KNat a'} -> {g : KNat a} -> {d : KNat b} 
    -> {d' : KNat b'} -> {env : BiEnv a' a b b'} 
  -> BiEnv2 a' a b b' env g' g d d' -> BiEnv2 a' a b b' env (S g') (S g) d d'
extl2 (InEnv2 sub stk) = InEnv2 (keepS sub) stk 

public export
extr2 : {a, b' : Nat} -> {g : KNat a} -> {d' : KNat b'} -> {env : BiEnv a' a b b'} -> BiEnv2 a' a b b' env g' g d d' -> BiEnv2 a' a b b' env g' g (S d) (S d')
extr2 (InEnv2 sube subc) = InEnv2 sube (keepC subc) 

public export
extlk : {a', a, b, b' : Nat} -> {g' : KNat a'} -> {g : KNat a} -> {d : KNat b} -> {d' : KNat b'} 
    -> {env : BiEnv a' a b b'} -> BiEnv2 a' a b b' env g' g d d' -> BiEnv2 (S a') (S a) b b' (extl env) (K g') (K g) d d'
extlk (InEnv2 x y) = InEnv2 (keepSK x) y 

public export
subVarBi : {a', b, b' : Nat} -> {g' : KNat a'} -> {d : KNat b} -> {d' : KNat b'} -> {env : BiEnv a' a b b'} 
      -> BiEnv2 a' a b b' env g' g d d' -> KFin g -> Value a' g' b' d'
subVarBi (InEnv2 {subb, subd} (ConsV2 x e) y) FZ = renValue idThin (subToTh subb) idThin2 (subToTh2Op subd) x  
subVarBi (InEnv2 (ConsV2 x e) y) (FS z) = subVarBi (InEnv2 e y) z 
subVarBi (InEnv2 (ConsVK t e) y) (SK z) = subVarBi (InEnv2 e y) z 
subVarBi (InEnv2 (ConsVK _ _) _) xl = ?ugh -- TODO: shouldn't be partial

public export
subCoVarBi : {a', b, b' : Nat} -> {g' : KNat a'} -> {d : KNat b} -> {d' : KNat b'} -> {env : BiEnv a' a b b'} 
      -> BiEnv2 a' a b b' env g' g d d' -> KFin d -> CoTerm a' g' b' d'
subCoVarBi (InEnv2 {suba, subg} l (ConsC2 c e)) FZ = renCoTerm (subToTh suba) idThin (subToTh2 subg) idThin2Op c 
subCoVarBi (InEnv2 l (ConsC2 c e)) (FS x) = subCoVarBi (InEnv2 l e) x 
subCoVarBi (InEnv2 l (ConsCK c e)) (SK x) = subCoVarBi (InEnv2 l e) x 
