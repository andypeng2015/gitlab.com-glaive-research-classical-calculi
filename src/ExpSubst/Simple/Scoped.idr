module ExpSubst.Simple.Scoped

import Data.List.Elem
import Ctxs.Run

import Ctxs.Cover
import Ctxs.SnocCover

public export
data Kind : Type where
  Set : Kind
  Op : Kind

public export
data Dual : Kind -> Kind -> Type where
  L : Dual Set Op
  R : Dual Op Set

public export
record Ctx (k : Kind) where
  constructor Con
  ctxg : SnocList (String, Kind)
  ctxd : List (String, Kind)

public export
Empty : Ctx k
Empty = Con [<] []

--public export
--data Elem : (k : Kind) -> Ty k -> Ctx -> Type where
--  Here  : Elem k x (x :: xs)
--  There : Elem k x ys -> Elem k x (y::ys)

public export
data ProDay : (p : k -> k -> k -> Type) -> (f, g : k -> Type) -> k -> Type where
  ProConv : {p : k -> k -> k -> Type} -> {a, b, c : k} -> p a b c
         -> f a -> g b -> ProDay p f g c

public export
apply : ({a : _} -> p1 a -> q1 a) -> ({a : _} -> p2 a -> q2 a)
      -> ProDay p p1 p2 m -> ProDay p q1 q2 m
apply f g (ProConv cov p1 p2) = ProConv cov (f p1) (g p2)

public export
data ProDay2 : (p1 : k1 -> k1 -> k1 -> Type) -> (p2 : k2 -> k2 -> k2 -> Type)
            -> (j, f : k1 -> k2 -> Type) -> k1 -> k2 -> Type where
  ProConv2 : {p1 : k1 -> k1 -> k1 -> Type} -> {p2 : k2 -> k2 -> k2 -> Type}
        -> j g1 d1 -> f g2 d2
        -> p1 g1 g2 g -> p2 d1 d2 d -> ProDay2 p1 p2 j f g d

--data ProDay : (p : k -> k -> k -> Type) -> (f, g : k -> Type) -> k -> Type where
--  ProConv : {p : k -> k -> k -> Type} -> p a b c
--         -> f a -> g b -> ProDay p f g c

public export
apply2 : ({0 a, b : _} -> p1 a b -> q1 a b) -> ({0 a, b : _} -> p2 a b -> q2 a b)
     -> ({0 a, b : _} -> ProDay2 c1 c2 p1 p2 a b -> ProDay2 c1 c2 q1 q2 a b)
apply2 f g (ProConv2 p1 p2 cov1 cov2) = ProConv2 (f p1) (g p2) cov1 cov2

--public export
--data DoubleCov : Ctx k -> Ctx k -> Ctx k -> Type where
--  Dbl : Cover g1 g2 g -> Cover d1 d2 d -> DoubleCov (Con g1 d1) (Con g2 d2) (Con g d)

public export
DoubleCov : Ctx k -> Ctx k -> Ctx k -> Type
DoubleCov l r b = (Cover l.ctxg r.ctxg b.ctxg, Cover l.ctxd r.ctxd b.ctxd)
--DoubleCov (Con g1 d1) (Con g2 d2) (Con g d) = (Cover g1 g2 g, Cover d1 d2 d)


public export
exr : (s : String) -> Kind -> Ctx k -> Ctx k
exr s k r = (Con r.ctxg ((s, k) :: r.ctxd))

public export
exl : (s : String) -> Kind -> Ctx k -> Ctx k
exl s k r = (Con (r.ctxg :< (s, k)) r.ctxd)

mutual
  public export
  data Cmd : Ctx k -> Type where
    C : {ctx : _} -> ProDay DoubleCov Term Match ctx -> Cmd ctx
--    C : {g1, g2, d1, d2, k : _} -> Cover g1 g2 g -> Cover d1 d2 d
--      -> Term (Con g1 k d1) -> Match (Con g2 k d2) -> Cmd (Con g d)

  public export
  data Term : Ctx k -> Type where
    Val : {ctx : Ctx k} -> Value ctx -> Term ctx
    Mu  : {k : Kind} -> {ctx : Ctx k} -> (s : String) -> Cmd (exr s k ctx) -> Term ctx
--    Mu  : (s : String) -> Cmd (Con g ((s, k) :: d)) -> Term ctx

  public export
  data Value : Ctx k -> Type where
    Var : {s : String} -> Value {k} (exl s k Empty)
    Pair  : ProDay DoubleCov Value Value (Con g d) -> Value (Con g d)
--    Pair  : Value (Con g d) -> Value (Con g d) -> Value (Con g d)
    Inl   : Value rec -> Value rec
    Inr   : Value rec -> Value rec
    Triv  : Value Empty
    Neg  : {op : Kind} -> Dual op k -> Value {k=op} (Con g d) -> Value {k} (Con g d)
    Down : {op : Kind} -> Dual op k -> Match (Con g d) -> Value (Con g d)
    Lam  : (l, r : String) -> Cmd (Con (g:< (l, Set)) ((r, Set)::d)) -> Value (Con g d)
    -- TODO: Compare with Lam that has proper kinds

  public export
  data Match : Ctx k -> Type where
    CoVar : {s : String} -> Match {k} (exr s k Empty)
    Mut     : (s : String) -> {k : Kind} -> {ctx : Ctx k}
          -> Cmd (exl s k ctx) -> Match ctx
    MatP    : (sa, sb : String) -> Cmd (Con (g :< (sa, k) :< (sb, k)) d) -> Match (Con g d)
    MatS    : (sa, sb : String) -> Cmd (Con (g :< (sa, k)) d) -> Cmd (Con (g :< (sb, k)) d) -> Match (Con g d)
    AppC    : Value (Con g d) -> Match (Con g d) -> Match (Con g d)
    MatNeg : {op : Kind} -> Dual op k -> (s : String) -> Cmd {k} (exl s op ctx) -> Match {k} ctx
    MatDown : {op : Kind} -> Dual op k -> (s : String) -> Cmd {k} (exr s op ctx) -> Match {k} ctx

data BiEnv : Ctx k -> Ctx k -> Type where
  NilE : BiEnv Empty Empty
  ConsL : (s : String) -> (k'' : Kind) -> {0 o, l : Ctx k''} -> ProDay DoubleCov Value ((\arg => BiEnv arg o)) l -> BiEnv l (exl s k'' o)
  ConsR : (s : String) -> (k'' : Kind) -> {0 o, l : Ctx k''} -> ProDay DoubleCov Match ((\arg => BiEnv arg o)) l -> BiEnv l (exr s k'' o)

--  ConsL : (s : String) -> Value (Con g1 d1) -> Cover g1 g2 g -> Cover d1 d2 d
--      -> BiEnv (Con g d) (Con g' d') -> BiEnv (Con g d) (Con (g' :< (s, k)) d')

--subst (Pair (ProConv cov l r)) env = Pair $ apply (subst l) (subst r) (splitSubPro cov env)

split : DoubleCov a b g -> BiEnv d g -> ProDay DoubleCov (\argTy => BiEnv argTy a) (\arg => BiEnv arg b) d

singletonR : {s, k''', g : _} -> DoubleCov (exr s k''' Empty) g (exr s k''' g)
singletonR = (idRight, Left idRight)

singletonL : {s, k''', g : _} -> DoubleCov (exl s k''' Empty) g (exl s k''' g)
--singletonL = (idRight, Left idRight)

extr : (s : String) -> {k' : Kind} -> {g, d : Ctx k'} ->  BiEnv g d -> BiEnv (exr s k' g) (exr s k' d)
extr s env = ConsR s k' (ProConv (idRight, Left idRight) CoVar env)


mutual
  subst : {g, d : _} -> Cmd g -> BiEnv d g -> Cmd d
  subst (C (ProConv cov t m)) env = C $ apply (substTerm t) (substMatch m) (split cov env)
--  subst env (C x y z w) = ?abx_0

  substTerm : {g, d : _} -> Term g -> BiEnv d g -> Term d
  substTerm (Val x)  env = Val $ substValue x env
  substTerm (Mu s x) env = Mu s $ subst x (extr s env)

  substValue : {g, d : _} -> Value g -> BiEnv d g -> Value d
  substValue Var (ConsL {o=(Con ([<]) [])} s k (ProConv x y NilE)) = ?sdsad_14
  substValue (Pair pro) env = ?sdsad_1
  substValue (Inl x) env = ?sdsad_2
  substValue (Inr x) env = ?sdsad_3
  substValue Triv NilE  = Triv
  substValue (Neg x y)   env = ?sdsad_5
  substValue (Down x y)  env = ?sdsad_6
  substValue (Lam l r x) env  = ?sdsad_7

  substMatch : {g, d : _} -> Match g -> BiEnv d g -> Match d
  substMatch CoVar (ConsR {o=(Con ([<]) [])} s k (ProConv x y NilE))  = ?xs_9
  substMatch (Mut s x)        env = ?xs_1
  substMatch (MatP sa sb x)   env = ?xs_2
  substMatch (MatS sa sb x y) env = ?xs_3
  substMatch (MatNeg x s y)   env = ?xs_4
  substMatch (MatDown x s y)  env = ?xs_5
  substMatch (AppC x y)       env = ?xs_6

idEnv : {g : _} -> BiEnv g g

--subst1 :  {g, d : _} -> (s : String) -> {k : Kind} -> Cover g1 g2 g -> Cover d1 d2 d -> Cmd (Con (g2 :< (s, k)) d2) -> Value (Con g1 d1) -> Cmd (Con g d)

subst1 :  {g, d : _} -> (s : String) -> {k : Kind} -> Cover g1 g2 g -> Cover d1 d2 d -> Cmd (Con (g2 :< (s, k)) d2) -> Value (Con g1 d1) -> Cmd (Con g d)
--subst1 s c1 c2 body val = subst body (ConsL s k $ ProConv ?xas ?covs ?xx )
  --subst body (ConsL s val c1 c2 ?ids)

cosubst1 : Cmd (Con g1 ((_, k) :: d1)) -> Match (Con g2 d2) -> Cmd (Con g d)

-- One cover
reduce : {g, d : _} -> Cmd (Con g d) -> Run (Cmd (Con g d))
reduce (C $ ProConv {b=Con g d} (covg, covd) (Mu _ c) e)        = Ok $ (cosubst1 c e)
reduce (C $ ProConv {a=Con g d} (covg, covd) (Val v) (Mut s c)) = Ok $ subst1 s covg covd c v
reduce (C $ ProConv covgcovd (Val (Pair cov)) (MatP sa sb v)) = ?reduce_rhs_12
reduce (C $ ProConv covgcovd (Val (Inl z)) (MatS sa sb w v))  = ?reduce_rhs_14
reduce (C $ ProConv covgcovd (Val (Inr z)) (MatS sa sb w v))  = ?redsuce_rhs_14
reduce (C $ ProConv (covg, covd) (Val (Neg R m)) (MatNeg {op = Op} R s c))
  = Ok $ subst1 s covg covd c m
reduce (C $ ProConv (covg, covd) (Val (Neg L m)) (MatNeg {op = Set} L s c))
  = Ok $ subst1 s covg covd c m
reduce (C $ ProConv (covg, covd) (Val (Down z w)) (MatDown x s y)) = ?reduce_rhs_17
reduce (C $ ProConv (covg, covd) (Val (Lam l r z)) (AppC x y)) = ?reduce_rhs_19

reduce _ = Stop


{- Version with old BiEnv
ext : {g, d, k : _} -> (s : String) -> BiEnv g g' d' d -> BiEnv g g' ((s, k) :: d') ((s, k) :: d)
--ext s env = ConsR s CoVar idRight (Left idRight) env

data BiEnv : (g, g' : SnocList (String, Kind)) -> (d, d' : List (String, Kind)) -> Type where
  NilE : BiEnv [<] [<] [] []
  ConsL : (s : String) -> Value (Con g1 d1) -> Cover g1 g2 g -> Cover d1 d2 d
      -> BiEnv g2 g' d' d2 -> BiEnv g (g' :< (s, k)) d' d
  ConsR : (s : String) -> Match (Con g1 d1) -> Cover g1 g2 g -> Cover d1 d2 d
      -> BiEnv g2 g' d' d2 -> BiEnv g g' ((s, k) :: d') d

mutual
  subst' : {g, d, d', g' : _} -> BiEnv g g' d' d -> Cmd (Con g' d') -> Cmd (Con g d)
  subst' env (C (ProConv cov t m)) = ?zzs --C $ apply (?xx t) ?sub2 (split cov env)
--  subst env (C x y z w) = ?abx_0

  substTerm' : {g, d, d', g' : _} -> Term (Con g' d') -> BiEnv g g' d' d -> Term (Con g d)
  substTerm' (Val x)  env = ?xksc_0
  substTerm' (Mu s x) env = Mu s $ subst' (ext s env) x

  substValue' : {g, d, d', g' : _} -> BiEnv g g' d' d -> Value (Con g' d') -> Value (Con g d)
--  substValue (ConsL s x y z NilE) Var = ?sdsad_10

  substMatch' : {g, d, d', g' : _} -> BiEnv g g' d' d -> Match (Con g' d') -> Match (Con g d)
--  substMatch (ConsR s x y z NilE) CoVar = ?xs_9

-- | Version with two covers
--reduce : {g, d : _} -> Cmd (Con g d) -> Run (k ** Cmd (Con g d))
--reduce (C covg covd (Mu _ c) e) = Ok $ (k ** cosubst1 c e)
--reduce (C covg covd (Val v) (Mut s c)) = Ok $ (k ** subst1 s covg covd c v)
--reduce (C covg covd (Val (Pair z w)) (MatP sa sb v)) = ?reduce_rhs_12
--reduce (C covg covd (Val (Inl z)) (MatS sa sb w v))  = ?reduce_rhs_14
--reduce (C covg covd (Val (Inr z)) (MatS sa sb w v))  = ?redsuce_rhs_14
--reduce (C covg covd (Val (Neg R m)) (MatNeg {op = Op} R s c))  = Ok $ (Op ** subst1 s covg covd c m)
--reduce (C covg covd (Val (Neg L m)) (MatNeg {op = Set} L s c)) = Ok $ (Set ** subst1 s covg covd c m)
--reduce (C covg covd (Val (Down z w)) (MatDown x s y)) = ?reduce_rhs_17
--reduce (C covg covd (Val (Lam l r z)) (AppC x y)) = ?reduce_rhs_19
--reduce (C covg covd _ c) = Stop

-- Reference
--reduce (C (Mu c) e)                     = Ok $ cosubst1P c e
--reduce (C (Val v) (MutP c))             = Ok $ subst1P c v
--reduce (C (Val (Pair t u)) (MatP c))    = Ok $ subst2P c t u
--reduce (C (Val (Inl v)) (MatS l _))     = Ok $ subst1P l v
--reduce (C (Val (Inr v)) (MatS _ r))     = Ok $ subst1P r v
--reduce (C (Val (NotNR s)) (MatNegL c))  = Ok $ subst1N c s
--reduce (C (Val (DownR t)) (MatDown c))  = Ok $ cosubst1N c t

{-

data Env : SnocList (String, Kind) -> SnocList (String, Kind) -> List (String, Kind) -> Type where
  NilV  : Env [<] [<] []
  ConsV : (s : String) -> Value (Con g1 k d1) -> Cover g1 g2 g -> Cover d1 d2 d
      -> Env g2 g' d2 -> Env g (g' :< (s, k)) d

data Stk : SnocList (String, Kind) -> List (String, Kind) -> List (String, Kind) -> Type where
  NilC  : Stk [<] [] []
  ConsC : (s : String) -> Match (Con g1 k d1) -> Cover g1 g2 g -> Cover d1 d2 d
      -> Stk g2 d' d2 -> Stk g ((s, k)::d') d

mutual
  subst : {g, d, d', g' : _} -> Env g g' d -> Stk g d d' -> Cmd (Con g' k d') -> Cmd (Con g d)
  subst env stk (C x y z w) = ?abx_0

  substTerm : {g, d, d', g' : _} -> Env g g' d -> Stk g d d' -> Term (Con g' k d') -> Term (Con g d)
  substTerm env stk (Val x) = ?xksc_0
  substTerm env stk (Mu s x) = ?xksc_1

  substValue : {g, d, d', g' : _} -> Env g g' d -> Stk g d d' -> Value (Con g' k d') -> Value (Con g d)
  substValue (ConsV s x y z w) stk Var = ?sdsad_8
  substValue env stk (Pair x y) = ?sdsad_1
  substValue env stk (Inl x) = ?sdsad_2
  substValue env stk (Inr x) = ?sdsad_3
  substValue env stk Triv = ?sdsad_4
  substValue env stk (Neg x y) = ?sdsad_5
  substValue env stk (Down x y) = ?sdsad_6
  substValue env stk (Lam l r x) = ?sdsad_7

  substMatch : {g, d, d', g' : _} -> Env g g' d -> Stk g d d' -> Match (Con g' k d') -> Match (Con g d)
  substMatch env (ConsC s x y z w) CoVar = ?xs_7
  substMatch env stk (Mut s x) = ?xs_1
  substMatch env stk (MatP sa sb x) = ?xs_2
  substMatch env stk (MatS sa sb x y) = ?xs_3
  substMatch env stk (MatNeg x s y) = ?xs_4
  substMatch env stk (MatDown x s y) = ?xs_5
  substMatch env stk (AppC x y) = ?xs_6