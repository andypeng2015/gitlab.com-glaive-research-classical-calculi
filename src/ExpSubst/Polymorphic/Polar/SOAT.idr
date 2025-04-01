module ExpSubst.Polymorphic.Polar.SOAT

import Ctxs.SubList
import Ctxs.Ctx1
import ExpSubst.Polymorphic.Polar.Kind
import ExpSubst.Polymorphic.Polar.Ty
import ExpSubst.Polymorphic.Polar.Raw
import ExpSubst.Polymorphic.Polar.Ctx
import Data.List.Quantifiers as List
import Data.List.Elem

%hide Data.List1.infixr.(:::)

mutual
  public export
  data Cmd : All NCtxs nms -> Ctxs (n, m) -> Type where
    C   : {k : Kind} -> Term ctx2 g k d -> Match ctx2 g k d -> Cmd ctx2 (MkCtxs k g d)

    Let : {k : Kind} -> {bienv : BiEnv n n' m m'}
       -> Cmd ctx2 (MkCtxs k g d)
       -> BiEnv2 ctx2 bienv g g' d d' -> Cmd ctx2 (MkCtxs k g' d')

    VarC : {z : String} -> {rec : NCtxs' z x y} -> IxElem {p=NCtxs, x, y, z} rec ctx2 -> Cmd {n=x, m=y} ctx2 (MkCtxs rec.kind rec.ctxg rec.ctxd)

  public export
  data Term : All NCtxs nms -> Ctx1 n -> Kind -> Ctx1 m -> Type where
    Val : Value ctx2 g k d -> Term ctx2 g k d
    Mu  : (s : String) -> (a : Ty n k m) -> Cmd ctx2 {n, m} (MkCtxs k g ((s, k) :: d)) -> Term ctx2 g k d

  public export
  data Value : All NCtxs nms -> Ctx1 n -> Kind -> Ctx1 m -> Type where
    Var : {s : String} -> Map1 {ks=n} s k g -> Value {n} ctx2 g k d
    Pair  : Value ctx2 g k d -> Value ctx2 g k d -> Value ctx2 g k d
    Inl   : Value ctx2 g k d -> Value ctx2 g k d
    Inr   : Value ctx2 g k d -> Value ctx2 g k d
    Triv  : Value ctx2 g k d
    Neg  : {op : Kind} -> Dual op k -> Value ctx2 g op d -> Value ctx2 g k d
    Down : {op : Kind} -> Dual op k -> Match ctx2 g op d -> Value ctx2 g k d
    Pack  : (a : Ty ls k rs) ->
      Value {n=ls, m=rs} ctx2 g k d -> Value {n=ls, m=rs} ctx2 g k d
    In : Value ctx2 g k d -> Value ctx2 g k d

  public export
  data Match : All NCtxs nms -> Ctx1 n -> Kind -> Ctx1 m -> Type where
    CoVar  : {s : String} -> Map1 {ks=m} s k d -> Match ctx2 {n, m} g k d
    Mut     : (s : Name) -> (a : Ty n k m) -> Cmd ctx2 {n, m} (MkCtxs k ((s, k)::g) d) -> Match ctx2 g k d
    MatP    : (sa, sb : Name) -> (a, b : Ty ls k rs) -> Cmd ctx2 (MkCtxs k ((sa, k)::(sb, k)::g) d)  -> Match {n=ls, m=rs} ctx2 g k d
    MatS    : (sa, sb : Name) -> (a, b : Ty ls k rs) -> Cmd ctx2 (MkCtxs k ((sa, k)::g) d)           -> Cmd ctx2  (MkCtxs k ((sb, k)::g) d) -> Match {n=ls, m=rs} ctx2 g k d
    Unpack  : (sf, k : String) -> (f : Ty ((k, s) :: ls) s rs) -> Cmd ctx2 (MkCtxs s ((sf, s) :: (k, s) ::: g) d) -> Match {n=ls, m=rs}  ctx2 g s d
    Out     : (sf, k : String) -> (f : Ty ((k, s) :: ls) s rs) -> Cmd ctx2 (MkCtxs s ((sf, s) :: g) d) -> Match {n=ls, m=rs}  ctx2 g s d -- (Fix f)
    MatNeg  : {op : Kind} -> Dual op k -> (s : Name) -> (a : Ty ls op rs) -> Cmd ctx2 (MkCtxs op ((s, op)::g) d) -> Match {n=ls, m=rs}  ctx2 g k d
    MatDown : {op : Kind} -> Dual op k -> (s : Name) -> (a : Ty ls op rs) -> Cmd ctx2 (MkCtxs op g ((s, op)::d)) -> Match {n=ls, m=rs}  ctx2 g k d

  public export
  0 Sub2 : {a, a', c : Ctx} -> All NCtxs nms -> Sub a a' d -> Ctx1 a -> Ctx1 a' -> Ctx1 c -> Type
  Sub2 ctx2 s g g' d = {s : String} -> {0 k : Kind} -> Map1 s k g -> Value ctx2 g' k d

  public export
  0 Stk2 : {a, b, b' : Ctx} -> All NCtxs nms ->  Stk a b b' -> Ctx1 a -> Ctx1 b -> Ctx1 b' -> Type
  Stk2 ctx2 s g d d' = {s : String} -> {0 k : Kind} -> Map1 s k d -> Match ctx2 g k d'

  public export
  data BiEnv2 : All NCtxs nms -> BiEnv a a' b b' -> Ctx1 a -> Ctx1 a' -> Ctx1 b -> Ctx1 b' -> Type where
    Env2 : {env : Sub a a' b'} -> {stk : Stk a' b b'}
        -> Sub2 ctx2 env g g' d' -> Stk2 ctx2 stk g' d d'
        -> BiEnv2 ctx2 (Env suba subb env stk) g g' d d'

mutual
  public export
  forgetCmd : Cmd ctx2 (MkCtxs k g d) -> Cmd k
  forgetCmd (C x y) = C (forgetTerm x) (forgetMatch y)
  forgetCmd (Let cmd env) = Let ("placeHolderName", One) Triv (forgetCmd cmd)
  forgetCmd (VarC {z} x) = VarC z

  public export
  forgetTerm : Term ctx2 g k d -> Term k
  forgetTerm (Val x) = Val $ forgetValue x
  forgetTerm (Mu s a x) = Mu' (s, (forgetTy a)) (forgetCmd x)

  public export
  forgetValue : Value ctx2 g k d -> Value k
  forgetValue (Var {s} x) = Var "tmpVar"
  forgetValue (Pair x y) = Pairs $ (forgetValue x :: forgetValue y :: Nil)
  forgetValue (Inl x) = Inl $ forgetValue x
  forgetValue (Inr x) = Inr $ forgetValue x
  forgetValue Triv = Triv
  forgetValue (Neg prf v) = Neg prf $ forgetValue v
  forgetValue (Down prf v) = Down prf $ forgetMatch v
  forgetValue (Pack a x) = Pack (forgetTy a) (forgetValue x)
  forgetValue (In x) = In $ forgetValue x

  public export
  forgetMatch : Match ctx2 g k d -> CoTerm k
  forgetMatch (CoVar {s} x)        = CoVar "tmpVar"
  forgetMatch (Mut s a x)          = Mut (s, forgetTy a) (forgetCmd x)
  forgetMatch (MatP sa sb a b x)   = Split [(sa, forgetTy a), (sb, forgetTy b)] (forgetCmd x)
  forgetMatch (MatS sa sb a b x y) = Case [(sa, forgetTy a, forgetCmd x), (sb, forgetTy b, forgetCmd y)]
  forgetMatch (Unpack sf k f x)  = Unpack  (sf, forgetTy f) k (forgetCmd x)
  forgetMatch (Out sf k f x)     = Out (sf, forgetTy f) k (forgetCmd x)
  forgetMatch (MatNeg x s a y)     = MatNeg x (s, forgetTy a) (forgetCmd y)
  forgetMatch (MatDown x s a y)    = MatDown x (s, forgetTy a) (forgetCmd y)


mutual
  public export
  {k : Kind} -> Show (Cmd ctx2 (MkCtxs k g d)) where
    showPrec d c = show $ forgetCmd c

  public export
  {k : Kind} -> Show (Term ctx2 g k d) where
    showPrec d v = show $ forgetTerm v

  public export
  {k : Kind} -> Show (Value ctx2 g k d) where
    showPrec d v = show $ forgetValue v

  public export
  {k : Kind} -> Show (Match ctx2 g k d) where
    showPrec d m = show $ forgetMatch m

  public export
  Show (BiEnv2 ctx2 env a a' b b') where
    showPrec d e = "Env"
