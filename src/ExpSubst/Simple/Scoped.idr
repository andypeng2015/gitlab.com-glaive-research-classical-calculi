module ExpSubst.Simple.Scoped

import Data.List.Elem
import Ctxs.Run

import Ctxs.Cover as C
import Ctxs.SnocCover as S
import Ctxs.Foc
import Ctxs.FocQuant

-- Version where we add Foc to the Ctx

public export
data Kind : Type where
  Set : Kind
  Op : Kind

public export
data Dual : Kind -> Kind -> Type where
  L : Dual Set Op
  R : Dual Op Set

public export
data Ty : Kind -> Type where
  Zero : Ty k
  Add : Ty k -> Ty k -> Ty k
  One : Ty k
  Mult : Ty k -> Ty k -> Ty k
  Not : Dual op k -> Ty op -> Ty k
  Shift : Dual op k -> Ty op -> Ty k

public export
record Ctx where
  constructor C
  ctxg : SnocList (String, Kind)
  foc : Foc Kind
  ctxd : List (String, Kind)

LCtx : Type
LCtx = SnocList (String, Kind)

RCtx : Type
RCtx = List (String, Kind)


public export
Empty : Kind -> Ctx
Empty k = C [<] (Yes k) []

--public export
--data Elem : (k : Kind) -> Ty k -> Ctx -> Type where
--  Here  : Elem k x (x :: xs)
--  There : Elem k x ys -> Elem k x (y::ys)

public export
DoubleCov : Ctx -> Ctx -> Ctx -> Type
DoubleCov l r b = (Cover l.ctxg r.ctxg b.ctxg, Cover l.ctxd r.ctxd b.ctxd)
--DoubleCov (C g1 d1) (C g2 d2) (C g d) = (Cover g1 g2 g, Cover d1 d2 d)

mutual
  public export
  data Cmd : Ctx -> Type where
    Cut : {g1, g2, d1, d2, k : _} -> Cover g1 g2 g -> Cover d1 d2 d
      -> Term (C g1 (Yes k) d1) -> Match (C g2 (Yes k) d2) -> Cmd (C g No d)

  public export
  data Term : Ctx -> Type where
    Val : Value (C l (Yes k) r) -> Term (C l (Yes k) r)
    Mu  : {k : Kind} -> (s : String) -> Cmd (C g No ((s, k) :: d)) -> Term (C g (Yes k) d)

  public export
  data Value : Ctx -> Type where
    Var : {s : String} -> Value (C [< (s, k)] (Yes k) [])

    Pair  : S.Cover g1 g2 g -> C.Cover d1 d2 d
        -> Value (C g1 (Yes k) d1) -> Value (C g2 (Yes k) d2) -> Value (C g (Yes k) d)
    Inl   : Value (C g (Yes k) d) -> Value (C g (Yes k) d)
    Inr   : Value (C g (Yes k) d) -> Value (C g (Yes k) d)
    Triv  : Value (C [<] (Yes k) [])
    Neg  : Dual op k -> Value (C g (Yes op) d) -> Value (C g (Yes k) d)
    Down : Dual op k -> Match (C g (Yes op) d) -> Value (C g (Yes k) d)
    Lam  : (l, r : String) -> Cmd (C (g:< (l, Set)) No ((r, Set)::d)) -> Value (C g (Yes Set) d)
    -- TODO: Compare with Lam that has proper kinds

  public export
  data Match : Ctx -> Type where
    CoVar : {s : String} -> Match (C [<] (Yes k) [(s, k)])
    Mut : (s : String) -> {k : Kind}
          -> Cmd ((C (g :< (s, k)) No d)) -> Match (C g (Yes k) d)
    MatP : (sa, sb : String) -> {k : _} -> Cmd (C (g :< (sa, k) :< (sb, k)) No d) -> Match (C g (Yes k) d)
    MatS : Cover g1 g2 g -> Cover d1 d2 d -> (sa, sb : String) -> Cmd (C (g1 :< (sa, k)) No d1)
        -> Cmd (C (g2 :< (sb, k)) No d2) -> Match (C g (Yes k) d)
    AppC :  Cover g1 g2 g -> Cover d1 d2 d -> Value (C g1 (Yes Set) d1) -> Match (C g2 (Yes Set) d2)
          -> Match (C g (Yes Set) d)
    MatNeg : Dual op k -> (s : String)  -> Cmd (C (g :< (s, op)) No d) -> Match (C g (Yes k) d)
    MatDown : Dual op k -> (s : String) -> (ann : Ty op) -> Cmd (C g No ((s, op) :: d)) -> Match (C g (Yes k) d)

data BiEnv : (LCtx, RCtx) -> (LCtx, RCtx) -> Type where
  NilE : BiEnv ([<], []) ([<], [])
  ConsL : (s : String) -> (k : Kind) -> S.Cover g1 g2 g -> C.Cover d1 d2 d
    -> BiEnv (g1, d1) (g', d') -> Value (C g2 (Yes k) d2) -> BiEnv (g, d) (g' :< (s, k), d')
  ConsR : (s : String) -> (k : Kind) -> S.Cover g1 g2 g -> C.Cover d1 d2 d
    -> BiEnv (g1, d1) (g', d') -> Match (C g2 (Yes k) d2) -> BiEnv (g, d) (g', (s, k) :: d')

extr : (s : String) -> (k : Kind) -> BiEnv (g', d') (g, d) -> BiEnv (g', (s, k) :: d') (g, (s, k) :: d)

extl : (s : String) -> (k : Kind) -> BiEnv (g', d') (g, d) -> BiEnv (g' :< (s, k), d') (g :< (s, k), d)

mutual
  subst : {g, d : _} -> Cmd (C g No d) -> BiEnv (g', d') (g, d) -> Cmd (C g' No d')
--  subst (Cut (ProConv cov t m)) env = Cut $ apply (substTerm t) (substMatch m) (split cov env)
  subst (Cut c1 c2 t m) env = ?abx_0

  substTerm : {g, d, g', d', k : _} -> Term (C g (Yes k) d)
          -> BiEnv (g', d') (g, d)
          -> Term (C g' (Yes k) d')
  substTerm (Val x)  env = Val $ substValue x env
  substTerm (Mu s x) env = Mu s $ subst x (extr s k env)

  substValue : {0 k : _} -> {g, d, g', d' : _} -> Value (C g (Yes k) d) -> BiEnv (g', d') (g, d) -> Value (C g' (Yes k) d')
  substValue Var (ConsL s k cov1 cov2 NilE v) = ?sdsad_16
  substValue (Pair cov1 cov2 l r) env   = ?sdsad_1
  substValue (Inl x) env      = Inl $ substValue x env
  substValue (Inr x) env      = Inr $ substValue x env
  substValue Triv NilE        = Triv
  substValue {k=Op} (Neg L y)   env  = Neg L $ substValue y env
  substValue {k=Set} (Neg R y)   env  = Neg R $ substValue y env
  substValue {k=Op} (Down L y)  env  = Down L $ substMatch y env
  substValue {k=Set} (Down R y)  env  = Down R $ substMatch y env
  substValue (Lam l r x) env  = Lam l r $ subst x (?wk2 env)

  substMatch : {g, d : _} -> Match (C g (Yes k) d) -> BiEnv (g', d') (g, d) -> Match (C g' (Yes k) d')
--  substMatch CoVar (ConsR {o=(C ([<]) (Yes k) [])} s k (ProConv x y NilE))  = ?xs_9
  substMatch CoVar (ConsR s k cov1 cov2 NilE v)  = ?xs_11
  substMatch (Mut s x)        env = Mut s $ subst x (extl s k env)
  substMatch (MatP sa sb x)   env = MatP sa sb $ subst x (extl sb k (extl sa k env))
  substMatch (MatS c1 c2 sa sb x y) env = ?xs_3
  substMatch (MatNeg L s y)  env = MatNeg L s $ subst y (extl s Set env)
  substMatch (MatNeg R s y)  env = MatNeg R s $ subst y (extl s Op env)
  substMatch (MatDown L s ann y)  env = MatDown L s ann $ subst y (extr s Set env)
  substMatch (MatDown R s ann y)  env = MatDown R s ann $ subst y (extr s Op env)
  substMatch (AppC c1 c2 x y) env = ?xs_6

idEnv : {g : _} -> BiEnv g g

--subst1 :  {g, d : _} -> (s : String) -> {k : Kind} -> Cover g1 g2 g -> Cover d1 d2 d -> Cmd (C (g2 :< (s, k)) d2) -> Value (C g1 d1) -> Cmd (C g d)

subst1 :  {g, d : _} -> (s : String) -> {k : Kind} -> Cover g1 g2 g -> Cover d1 d2 d
  -> Cmd (C (g2 :< (s, k)) No d2) -> Value (C g1 (Yes k) d1) -> Cmd (C g No d)
--subst1 s c1 c2 body val = subst body (ConsL s k $ ProConv ?xas ?covs ?xx )
  --subst body (ConsL s val c1 c2 ?ids)

cosubst1 : (s : String) -> {k : Kind} -> Cover g1 g2 g -> Cover d1 d2 d
        -> Cmd (C g2 No ((_, k) :: d2)) -> Match (C g1 (Yes k) d1) -> Cmd (C g No d)

symCovS : S.Cover g1 g2 g -> S.Cover g2 g1 g
symCovS x = ?symCovS_rhs

symCovC : C.Cover g1 g2 g -> C.Cover g2 g1 g

-- without ProConv
reduce : {g, d : _} -> Cmd (C g No d) -> Run (Cmd (C g No d))
reduce (Cut covg covd (Mu s c) m) = Ok $ cosubst1 s (symCovS covg) (symCovC covd) c m
reduce (Cut covg covd (Val v) (Mut s c)) = Ok $ subst1 s covg covd c v
reduce (Cut covg covd (Val (Pair cov1 cov2 l r)) (MatP sa sb x)) = ?resduce_rhs_10
reduce (Cut covg covd (Val (Inl x)) (MatS c1 c2 sa sb y z)) = Ok $ subst1 sa ?covg' ?covd'' y x
reduce (Cut covg covd (Val (Inr x)) (MatS c1 c2 sa sb y z)) = Ok $ subst1 sb ?covg'' ?covd''' z x
reduce (Cut covg covd (Val (Neg L val)) (MatNeg L s cmd)) = Ok $ subst1 s covg covd cmd val
reduce (Cut covg covd (Val (Neg R val)) (MatNeg R s cmd)) = Ok $ subst1 s covg covd cmd val
reduce (Cut covg covd (Val (Down L val)) (MatDown L s _ cmd)) = Ok $ cosubst1 s covg covd cmd val
reduce (Cut covg covd (Val (Down R val)) (MatDown R s _ cmd)) = Ok $ cosubst1 s covg covd cmd val
reduce (Cut covg covd (Val (Lam l r x)) (AppC c1 c2 y z)) = ?resduce_rhs_15
reduce _ = Stop

-- Using ProConv
--reduce : {g, d : _} -> Cmd (C g No d) -> Run (Cmd (C g No d))
--reduce (Cut $ ProConv {b=C g (Yes k) d} (covg, covd) (Mu _ c) e)        = Ok $ (?cosubst1' c e)
--reduce (Cut $ ProConv {a=C g (Yes k) d} (covg, covd) (Val v) (Mut s c)) = Ok $ subst1 s covg covd c v
--reduce (Cut $ ProConv covgcovd (Val (Pair cov)) (MatP sa sb v)) = ?reduce_rhs_12
--reduce (Cut $ ProConv covgcovd (Val (Inl z)) (MatS sa sb w v))  = ?reduce_rhs_14
--reduce (Cut $ ProConv covgcovd (Val (Inr z)) (MatS sa sb w v))  = ?redsuce_rhs_14
--reduce (Cut $ ProConv (covg, covd) (Val (Neg R m)) (MatNeg {op = Op} R s c))
--  = Ok $ subst1 s covg covd c m
--reduce (Cut $ ProConv (covg, covd) (Val (Neg L m)) (MatNeg {op = Set} L s c))
--  = Ok $ subst1 s covg covd c m
--reduce (Cut $ ProConv (covg, covd) (Val (Down z w)) (MatDown x s y)) = ?reduce_rhs_17
--reduce (Cut $ ProConv (covg, covd) (Val (Lam l r z)) (AppC x y)) = ?reduce_rhs_19
--
--reduce _ = Stop
--

{- Version with old BiEnv
ext : {g, d, k : _} -> (s : String) -> BiEnv g g' d' d -> BiEnv g g' ((s, k) :: d') ((s, k) :: d)
--ext s env = ConsR s CoVar idRight (Left idRight) env

data BiEnv : (g, g' : SnocList (String, Kind)) -> (d, d' : List (String, Kind)) -> Type where
  NilE : BiEnv [<] [<] [] []
  ConsL : (s : String) -> Value (C g1 d1) -> Cover g1 g2 g -> Cover d1 d2 d
      -> BiEnv g2 g' d' d2 -> BiEnv g (g' :< (s, k)) d' d
  ConsR : (s : String) -> Match (C g1 d1) -> Cover g1 g2 g -> Cover d1 d2 d
      -> BiEnv g2 g' d' d2 -> BiEnv g g' ((s, k) :: d') d

mutual
  subst' : {g, d, d', g' : _} -> BiEnv g g' d' d -> Cmd (C g' d') -> Cmd (C g d)
  subst' env (Cut (ProConv cov t m)) = ?zzs --Cut $ apply (?xx t) ?sub2 (split cov env)
--  subst env (Cut x y z w) = ?abx_0

  substTerm' : {g, d, d', g' : _} -> Term (C g' d') -> BiEnv g g' d' d -> Term (C g d)
  substTerm' (Val x)  env = ?xksc_0
  substTerm' (Mu s x) env = Mu s $ subst' (ext s env) x

  substValue' : {g, d, d', g' : _} -> BiEnv g g' d' d -> Value (C g' d') -> Value (C g d)
--  substValue (ConsL s x y z NilE) Var = ?sdsad_10

  substMatch' : {g, d, d', g' : _} -> BiEnv g g' d' d -> Match (C g' d') -> Match (C g d)
--  substMatch (ConsR s x y z NilE) CoVar = ?xs_9

-- | Version with two covers
--reduce : {g, d : _} -> Cmd (C g d) -> Run (k ** Cmd (C g d))
--reduce (Cut covg covd (Mu _ c) e) = Ok $ (k ** cosubst1 c e)
--reduce (Cut covg covd (Val v) (Mut s c)) = Ok $ (k ** subst1 s covg covd c v)
--reduce (Cut covg covd (Val (Pair z w)) (MatP sa sb v)) = ?reduce_rhs_12
--reduce (Cut covg covd (Val (Inl z)) (MatS sa sb w v))  = ?reduce_rhs_14
--reduce (Cut covg covd (Val (Inr z)) (MatS sa sb w v))  = ?redsuce_rhs_14
--reduce (Cut covg covd (Val (Neg R m)) (MatNeg {op = Op} R s c))  = Ok $ (Op ** subst1 s covg covd c m)
--reduce (Cut covg covd (Val (Neg L m)) (MatNeg {op = Set} L s c)) = Ok $ (Set ** subst1 s covg covd c m)
--reduce (Cut covg covd (Val (Down z w)) (MatDown x s y)) = ?reduce_rhs_17
--reduce (Cut covg covd (Val (Lam l r z)) (AppC x y)) = ?reduce_rhs_19
--reduce (Cut covg covd _ c) = Stop

-- Reference
--reduce (Cut (Mu c) e)                     = Ok $ cosubst1P c e
--reduce (Cut (Val v) (MutP c))             = Ok $ subst1P c v
--reduce (Cut (Val (Pair t u)) (MatP c))    = Ok $ subst2P c t u
--reduce (Cut (Val (Inl v)) (MatS l _))     = Ok $ subst1P l v
--reduce (Cut (Val (Inr v)) (MatS _ r))     = Ok $ subst1P r v
--reduce (Cut (Val (NotNR s)) (MatNegL c))  = Ok $ subst1N c s
--reduce (Cut (Val (DownR t)) (MatDown c))  = Ok $ cosubst1N c t

{-

data Env : SnocList (String, Kind) -> SnocList (String, Kind) -> List (String, Kind) -> Type where
  NilV  : Env [<] [<] []
  ConsV : (s : String) -> Value (C g1 k d1) -> Cover g1 g2 g -> Cover d1 d2 d
      -> Env g2 g' d2 -> Env g (g' :< (s, k)) d

data Stk : SnocList (String, Kind) -> List (String, Kind) -> List (String, Kind) -> Type where
  NilC  : Stk [<] [] []
  ConsC : (s : String) -> Match (C g1 k d1) -> Cover g1 g2 g -> Cover d1 d2 d
      -> Stk g2 d' d2 -> Stk g ((s, k)::d') d

mutual
  subst : {g, d, d', g' : _} -> Env g g' d -> Stk g d d' -> Cmd (C g' k d') -> Cmd (C g d)
  subst env stk (Cut x y z w) = ?abx_0

  substTerm : {g, d, d', g' : _} -> Env g g' d -> Stk g d d' -> Term (C g' k d') -> Term (C g d)
  substTerm env stk (Val x) = ?xksc_0
  substTerm env stk (Mu s x) = ?xksc_1

  substValue : {g, d, d', g' : _} -> Env g g' d -> Stk g d d' -> Value (C g' k d') -> Value (C g d)
  substValue (ConsV s x y z w) stk Var = ?sdsad_8
  substValue env stk (Pair x y) = ?sdsad_1
  substValue env stk (Inl x) = ?sdsad_2
  substValue env stk (Inr x) = ?sdsad_3
  substValue env stk Triv = ?sdsad_4
  substValue env stk (Neg x y) = ?sdsad_5
  substValue env stk (Down x y) = ?sdsad_6
  substValue env stk (Lam l r x) = ?sdsad_7

  substMatch : {g, d, d', g' : _} -> Env g g' d -> Stk g d d' -> Match (C g' k d') -> Match (C g d)
  substMatch env (ConsC s x y z w) CoVar = ?xs_7
  substMatch env stk (Mut s x) = ?xs_1
  substMatch env stk (MatP sa sb x) = ?xs_2
  substMatch env stk (MatS sa sb x y) = ?xs_3
  substMatch env stk (MatNeg x s y) = ?xs_4
  substMatch env stk (MatDown x s y) = ?xs_5
  substMatch env stk (AppC x y) = ?xs_6