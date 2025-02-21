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
record Ctx where
  constructor Con
  ctxg : SnocList (String, Kind)
  kind : Kind
  ctxd : List (String, Kind)


--public export
--data Elem : (k : Kind) -> Ty k -> Ctx -> Type where
--  Here  : Elem k x (x :: xs)
--  There : Elem k x ys -> Elem k x (y::ys)

data ProDay : (p : k -> k -> k -> Type) -> (f, g : k -> Type) -> k -> Type where
  ProConv : {p : k -> k -> k -> Type} -> p a b c
         -> f a -> g b -> ProDay p f g c

public export
apply : ({0 a : _} -> p1 a -> q1 a) -> ({0 a : _} -> p2 a -> q2 a)
      -> ProDay p p1 p2 m -> ProDay p q1 q2 m
apply f g (ProConv cov p1 p2) = ProConv cov (f p1) (g p2)

public export
data ProDay2 : (p1 : k1 -> k1 -> k1 -> Type) -> (p2 : k2 -> k2 -> k2 -> Type)
            -> (j, f : k1 -> k2 -> Type) -> k1 -> k2 -> Type where
  ProConv2 : {p1 : k1 -> k1 -> k1 -> Type} -> {p2 : k2 -> k2 -> k2 -> Type}
        -> j g1 d1 -> f g2 d2
        -> p1 g1 g2 g -> p2 d1 d2 d ->  ProDay2 p1 p2 j f g d

--data ProDay : (p : k -> k -> k -> Type) -> (f, g : k -> Type) -> k -> Type where
--  ProConv : {p : k -> k -> k -> Type} -> p a b c
--         -> f a -> g b -> ProDay p f g c

public export
apply2 : ({0 a, b : _} -> p1 a b -> q1 a b) -> ({0 a, b : _} -> p2 a b -> q2 a b)
     -> ({0 a, b : _} -> ProDay2 c1 c2 p1 p2 a b -> ProDay2 c1 c2 q1 q2 a b)
apply2 f g (ProConv2 p1 p2 cov1 cov2) = ProConv2 (f p1) (g p2) cov1 cov2

DoubleCov : Ctx -> Ctx -> Ctx -> Type
DoubleCov (Con g1 k d1) (Con g2 k d2) (Con g k d) = (Cover g1 g2 g, Cover d1 d2 d)
mutual
  public export
  data Cmd : Ctx -> Type where
    C : ProDay DoubleCov Term Match (Con g k d) -> Cmd (Con g k d)
--    C : {g1, g2, d1, d2, k : _} -> Cover g1 g2 g -> Cover d1 d2 d
--      -> Term (Con g1 k d1) -> Match (Con g2 k d2) -> Cmd (Con g k d)

  public export
  data Term : Ctx -> Type where
    Val : Value (Con g k d) -> Term (Con g k d)
    Mu  : (s : String) -> Cmd (Con g k ((s, k) :: d)) -> Term (Con g k d)

  public export
  data Value : Ctx -> Type where
    Var : {s : String} -> Value (Con [< (s, k)] k [])
    Pair  : ProDay DoubleCov Value Value (Con g k d) -> Value (Con g k d)
--    Pair  : Value (Con g k d) -> Value (Con g k d) -> Value (Con g k d)
    Inl   : Value (Con g k d) -> Value (Con g k d)
    Inr   : Value (Con g k d) -> Value (Con g k d)
    Triv  : Value (Con [<] k [])
    Neg  : {op : Kind} -> Dual op k -> Value (Con g op d) -> Value (Con g k d)
    Down : {op : Kind} -> Dual op k -> Match (Con g op d) -> Value (Con g k d)
    Lam  : (l, r : String) -> Cmd (Con (g:< (l, Set)) Set ((r, Set)::d)) -> Value (Con g Set d)
    -- TODO: Compare with Lam that has proper kinds

  public export
  data Match : Ctx -> Type where
    CoVar : {s : String} -> Match (Con [<] k [(s, k)])
    Mut     : (s : String) -> Cmd (Con (g :< (s, k)) k d) -> Match (Con g k d)
    MatP    : (sa, sb : String) -> Cmd (Con (g :< (sa, k) :< (sb, k)) k d) -> Match (Con g k d)
    MatS    : (sa, sb : String) -> Cmd (Con (g :< (sa, k)) k d) -> Cmd (Con (g :< (sb, k)) k d) -> Match (Con g k d)
    MatNeg  : {op : Kind} -> Dual op k -> (s : String) -> Cmd (Con (g :< (s, op)) op d) -> Match (Con g k d)
    MatDown : {op : Kind} -> Dual op k -> (s : String) -> Cmd (Con g op ((s, op)::d)) -> Match (Con g k d)
    AppC    : Value (Con g Set d) -> Match (Con g Set d) -> Match (Con g Set d)

data BiEnv : (g, g' : SnocList (String, Kind)) -> (d, d' : List (String, Kind)) -> Type where
  NilE : BiEnv [<] [<] [] []
  ConsL : (s : String) -> Value (Con g1 k d1) -> Cover g1 g2 g -> Cover d1 d2 d
      -> BiEnv g2 g' d' d2 -> BiEnv g (g' :< (s, k)) d' d
  ConsR : (s : String) -> Match (Con g1 k d1) -> Cover g1 g2 g -> Cover d1 d2 d
      -> BiEnv g2 g' d' d2 -> BiEnv g g' ((s, k) :: d') d

--subst (Pair (ProConv cov l r)) env = Pair $ apply (subst l) (subst r) (splitSubPro cov env)


mutual
  subst : {g, d, d', g' : _} -> BiEnv g g' d' d -> Cmd (Con g' k d') -> Cmd (Con g k d)
  subst envstk (C pro) = ?abx_0
--  subst envstk (C x y z w) = ?abx_0

  substTerm : {g, d, d', g' : _} -> BiEnv g g' d' d -> Term (Con g' k d') -> Term (Con g k d)
  substTerm envstk (Val x) = ?xksc_0
  substTerm envstk (Mu s x) = ?xksc_1

  substValue : {g, d, d', g' : _} -> BiEnv g g' d' d -> Value (Con g' k d') -> Value (Con g k d)
  substValue (ConsL s x y z NilE) Var = ?sdsad_10
  substValue envstk (Pair pro) = ?sdsad_1
--  substValue envstk (Pair x y) = ?sdsad_1
  substValue envstk (Inl x) = ?sdsad_2
  substValue envstk (Inr x) = ?sdsad_3
  substValue NilE Triv = Triv
  substValue envstk (Neg x y)  = ?sdsad_5
  substValue envstk (Down x y) = ?sdsad_6
  substValue envstk (Lam l r x) = ?sdsad_7

  substMatch : {g, d, d', g' : _} -> BiEnv g g' d' d -> Match (Con g' k d') -> Match (Con g k d)
  substMatch (ConsR s x y z NilE) CoVar = ?xs_9
  substMatch envstk (Mut s x) = ?xs_1
  substMatch envstk (MatP sa sb x) = ?xs_2
  substMatch envstk (MatS sa sb x y) = ?xs_3
  substMatch envstk (MatNeg x s y) = ?xs_4
  substMatch envstk (MatDown x s y) = ?xs_5
  substMatch envstk (AppC x y) = ?xs_6

idEnv : {g, d : _} -> BiEnv g g d d

subst1 :  {g, d, g1, g2, d1, d2, k : _} -> (s : String) -> Cover g1 g2 g -> Cover d1 d2 d -> Cmd (Con (g2 :< (s, k)) k d2) -> Value (Con g1 k d1) -> Cmd (Con g k d)
subst1 s c1 c2 body val = subst (ConsL s val c1 c2 idEnv) body

cosubst1 : Cmd (Con g1 k ((_, k) :: d1)) -> Match (Con g2 k d2) -> Cmd (Con g k d)

-- One cover
reduce : {g, d : _} -> Cmd (Con g k d) -> Run (k ** Cmd (Con g k d))

-- | Version with two covers
--reduce : {g, d : _} -> Cmd (Con g k d) -> Run (k ** Cmd (Con g k d))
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
  subst : {g, d, d', g' : _} -> Env g g' d -> Stk g d d' -> Cmd (Con g' k d') -> Cmd (Con g k d)
  subst env stk (C x y z w) = ?abx_0

  substTerm : {g, d, d', g' : _} -> Env g g' d -> Stk g d d' -> Term (Con g' k d') -> Term (Con g k d)
  substTerm env stk (Val x) = ?xksc_0
  substTerm env stk (Mu s x) = ?xksc_1

  substValue : {g, d, d', g' : _} -> Env g g' d -> Stk g d d' -> Value (Con g' k d') -> Value (Con g k d)
  substValue (ConsV s x y z w) stk Var = ?sdsad_8
  substValue env stk (Pair x y) = ?sdsad_1
  substValue env stk (Inl x) = ?sdsad_2
  substValue env stk (Inr x) = ?sdsad_3
  substValue env stk Triv = ?sdsad_4
  substValue env stk (Neg x y) = ?sdsad_5
  substValue env stk (Down x y) = ?sdsad_6
  substValue env stk (Lam l r x) = ?sdsad_7

  substMatch : {g, d, d', g' : _} -> Env g g' d -> Stk g d d' -> Match (Con g' k d') -> Match (Con g k d)
  substMatch env (ConsC s x y z w) CoVar = ?xs_7
  substMatch env stk (Mut s x) = ?xs_1
  substMatch env stk (MatP sa sb x) = ?xs_2
  substMatch env stk (MatS sa sb x y) = ?xs_3
  substMatch env stk (MatNeg x s y) = ?xs_4
  substMatch env stk (MatDown x s y) = ?xs_5
  substMatch env stk (AppC x y) = ?xs_6