module ExpSubst.Polymorphic.Polar.Scoped

import ExpSubst.Polymorphic.Polar.Kind
import Data.List.Elem
import Ctxs.Foc
import Ctxs.FocQuant

public export
Map : a -> b -> List (a, b) -> Type
Map a b xs = Elem (a, b) xs

public export
TCtx : Type
TCtx = List (Name, Kind)

public export
data Ty : TCtx -> Kind -> TCtx -> Type where
  TVar : {s : String} -> Map s k g -> Ty g k d
  TCoVar : {s : String} -> Map s k d -> Ty g k d
  Zero : Ty g k d
  One : Ty g k d
  Mult : Ty g k d -> Ty g k d -> Ty g k d
  Add : Ty g k d -> Ty g k d -> Ty g k d
  MuT : (s : String) -> Ty ((s, Set) :: g) Set d -> Ty g Set d
  NuT : (s : String) -> Ty g Op ((s, Op) :: d) -> Ty g Op d
  Exists : (s : String) -> Ty ((s, Set) :: g) k d -> Ty g Set d
  Forall : (s : String) -> Ty g k ((s, Op) :: d) -> Ty g Op d
  Not : Dual c op -> Ty g c d -> Ty g op d
  Shift : Dual c op -> Ty g c d -> Ty g op d

public export
subst1t :  Ty ((s, Set) :: ls) Set rs -> Ty ls Set rs -> Ty ls Set rs

export infixr 5 ::<
export infixl 5 ::>

public export
data Ctx1 : (a : Type) -> (List a, List a) -> Type where
  Nil : Ctx1 a ([], [])
  (::) : a -> Ctx1 a (g, d) -> Ctx1 a (g, d)
  (::<) : (k : a) -> Ctx1 a (g, d) -> Ctx1 a (k :: g, d)
  (::>) : (k : a) -> Ctx1 a (g, d) -> Ctx1 a (g, k :: d)

public export
record Ctx (ls, rs : TCtx) where
  constructor C
  ctxg : Ctx1 (String, Kind) (ls, rs)
  foc : Foc Kind
  ctxd : Ctx1 (String, Kind) (ls, rs)

public export
data IxCover : {o1, o2 : TCtx} -> (g1, g2, g3 : Ctx1 (String, Kind) (o1, o2)) -> Type where
  Stop : IxCover [] [] []
  PlusOneL : {o : TCtx} -> IxCover g1 g2 g3 -> IxCover (a ::< g1) (a ::< g2) (a ::< g3)
  PlusOneR : {o : TCtx} -> IxCover g1 g2 g3 -> IxCover (a ::> g1) (a ::> g2) (a ::> g3)
  Left : {o : TCtx} -> IxCover g1 g2 g3 -> IxCover (s :: g1) g2 (s :: g3 )
  Right : {o : TCtx} -> IxCover g1 g2 g3 -> IxCover g1 (s :: g2) (s :: g3)
  Both : {o : TCtx} -> IxCover g1 g2 g3 -> IxCover (s :: g1) (s :: g2) (s :: g3)

mutual
  public export
  data Cmd : Ctx ls rs -> Type where
    Cut : IxCover g1 g2 g -> IxCover d1 d2 d
        -> Term (C g1 (Yes k) d1) -> Match (C g2 (Yes k) d2) -> Cmd (C g No d)

  public export
  data Term : Ctx ls rs -> Type where
    Val : Value (C l (Yes k) r) -> Term (C l (Yes k) r)
    Mu  : {k : Kind} -> (s : String) -> Cmd (C g No ((s, k) :: d)) -> Term (C g (Yes k) d)

  public export
  data Value : Ctx ls rs -> Type where
    Var : {s : String} -> Value (C [(s, k)] (Yes k) [])
    Pair  : IxCover g1 g2 g -> IxCover d1 d2 d
        -> Value (C g1 (Yes k) d1) -> Value (C g2 (Yes k) d2) -> Value (C g (Yes k) d)
    Inl   : Value (C g (Yes k) d) -> Value (C g (Yes k) d)
    Inr   : Value (C g (Yes k) d) -> Value (C g (Yes k) d)
    Triv  : Value (C [] (Yes k) [])
    Neg  : Dual op k -> Value (C g (Yes op) d) -> Value (C g (Yes k) d)
    Down : Dual op k -> Match (C g (Yes op) d) -> Value (C g (Yes k) d)
    Pack  : (a : Ty ls k rs) -> Value (C g (Yes k) d) -> Value (C g (Yes k) d)
    In  : Value (C g (Yes k) d) -> Value (C g (Yes k) d)

  public export
  data Match : Ctx ls rs -> Type where
    CoVar : {s : String} -> Match (C [] (Yes k) [(s, k)])
    Unpack : (trm, ty : String) -> Cmd {ls=(ty, k) :: ls} (C ((trm, k) :: ((ty, k) ::< g)) No ((ty, k) ::< d))
          -> Match {ls} (C g (Yes k) d)
    Mut : (s : String) -> {k : Kind}
          -> Cmd ((C ((s, k) :: g) No d)) -> Match (C g (Yes k) d)
    MatP : (sa, sb : String) -> Cmd (C ((sa, k) :: (sb, k) :: g) No d) -> Match (C g (Yes k) d)
    MatS : IxCover g1 g2 g -> IxCover d1 d2 d -> (sa, sb : String) -> Cmd (C ((sa, k)::g1) No d1)
        -> Cmd (C ((sb, k)::g2) No d2) -> Match (C g (Yes k) d)
    MatNeg : Dual op k -> (s : String) -> Cmd (C ((s, op)::g) No d) -> Match (C g (Yes k) d)
    MatDown : Dual op k -> (s : String) -> (ann : Ty ls op rs)
          -> Cmd (C g No ((s, op) :: d)) -> Match (C g (Yes k) d)
    Out   : {tyVar : String} -> (sf : String) -> (ann : Ty ((tyVar, k) :: n) k m)
      -> Cmd (C ((sf, k) :: g) No d) -> Match (C g (Yes k) d)
