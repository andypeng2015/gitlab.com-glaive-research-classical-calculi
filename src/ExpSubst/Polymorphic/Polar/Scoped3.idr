module ExpSubst.Polymorphic.Polar.Scoped3

import ExpSubst.Polymorphic.Polar.Ty
import ExpSubst.Polymorphic.Polar.Kind

import Data.List.Elem
import ExpSubst.Polymorphic.Polar.Ctx


%hide Data.List1.infixr.(:::)


export infixr 5 ::>
export infixr 5 ::<

-- Now using records

--DoubleList : (a, b : Type) -> Type
--DoubleList a b = (List a, List b)
--
--nilD : DoubleList a b
--nilD = ([], [])
--
--consL : a -> DoubleList a b -> DoubleList a b
--consL a (as, bs) = (a::as, bs)
--
--consR : b -> DoubleList a b -> DoubleList a b
--consR b (as, bs) = (as, b::bs)

public export
data Ctx1 : (a : Type) -> (List a, List a) -> Type where
  Nil : Ctx1 a ([], [])
  (::) : a -> Ctx1 a (g, d) -> Ctx1 a (g, d)
  (::<) : (k : a) -> Ctx1 a (g, d) -> Ctx1 a (k :: g, d)
  (::>) : (k : a) -> Ctx1 a (g, d) -> Ctx1 a (g, k :: d)


public export
record DoubleCtx (ls, rs : List (String, Kind)) where
  constructor Ctx
  ctx1g : Ctx1 (String, Kind) (ls, rs)
  ctx1d : Ctx1 (String, Kind) (ls, rs)

public export
nilD : DoubleCtx [] []
nilD = Ctx Nil Nil

public export
consL : (String, Kind) -> DoubleCtx ls rs -> DoubleCtx ls rs
consL a (Ctx g d) = Ctx (a::g) d

public export
consR : (String, Kind) -> DoubleCtx ls rs -> DoubleCtx ls rs
consR a (Ctx g d) = Ctx g (a::d)

public export
consKL' : (k : (String, Kind)) -> DoubleCtx ls rs -> DoubleCtx (k :: ls) rs
consKL' a (Ctx g d) = Ctx (a ::< g) (a ::< d)

consKR' : (k : (String, Kind)) -> DoubleCtx ls rs -> DoubleCtx ls (k :: rs)
consKR' a (Ctx g d) = Ctx (a ::> g) (a ::> d)

mutual
  public export
  data Cmd : (k : Kind) -> DoubleCtx ls rs -> Type where
    C : Term {ls, rs} k (Ctx g d) -> Match {ls, rs} k (Ctx g d) -> Cmd {ls, rs} k (Ctx g d)

  public export
  data Term : (k : Kind) -> DoubleCtx ls rs -> Type where
    Val : Value k (Ctx g d) -> Term k (Ctx g d)
    Mu  : (s : String) -> Cmd {ls, rs} k  (Ctx g ((s, k) :: d)) -> Term {ls, rs} k (Ctx g d)

  public export
  data Value : (k : Kind) -> DoubleCtx ls rs -> Type where
--    Var : {s : String} -> Map1 {ks} s k g -> Value {ls=ks, rs} k (Ctx g d)
    Pair  : Value k (Ctx g d) -> Value k (Ctx g d) -> Value k (Ctx g d)
    Inl   : Value k (Ctx g d) -> Value k (Ctx g d)
    Inr   : Value k (Ctx g d) -> Value k (Ctx g d)
    Triv : Value k (Ctx g d)
    In   :  Value k (Ctx g d) -> Value k (Ctx g d)
    Pack  : (a : Ty ls k rs) -> Value k (Ctx g d) -> Value k (Ctx g d)

--    Neg  : {op : Kind} -> Dual op k -> Value g op d -> Value k (Ctx g d)
--    Down : {op : Kind} -> Dual op k -> Match g op d -> Value k (Ctx g d)


  public export
  data Match : (k : Kind) -> DoubleCtx ls rs -> Type where
--    CoVar  : {s : String} -> Map1 {ks} s k d -> Match {ls, rs=ks} k (Ctx g d)
    Mut     : (s : Name) -> Cmd k {ls, rs} (Ctx ((s, k)::g) d) -> Match {ls, rs} k (Ctx g d)

    MatP    : (sa, sb : Name) -> Cmd k {ls, rs} ((consL (sa, k) (consL (sb, k) (Ctx g d))))  -> Match {ls, rs} k (Ctx g d)
    MatS    : (sa, sb : Name) -> Cmd k {ls, rs} (consL (sa, k) (Ctx g d))
           -> Cmd k {ls, rs} (consL (sb, k) (Ctx g d)) -> Match {ls, rs} k (Ctx g d)
    Unpack  : (sf, sk : String) -> Cmd {ls=(sk, k)::ls, rs} k (consL (sf, k) (consKL' (sk, k) (Ctx g d))) -> Match {ls, rs} k (Ctx g d)
--    Unpack  : (sf, sk : String) -> Cmd {ls, rs} k ((Set, sf) :: ((k, s) ::< g), d) -> Match {ls, rs} k (Ctx g d)

    Iter  : Cmd k (Ctx ((s, Set) :: gns) dns)
        -> Match k (Ctx gns dns)
--    Iter  : Cmd k ls rs (Ctx ((s, Set) :: gns) dns) (Cons2 s (Let1 f b) gtys, dtys)
--        -> CoTerm ls rs (Ctx gns dns) (gtys, dtys) (Fix s f)

--    -- Iter where the output is `a`, ie (f a -> a)
--    Iter'  : Cmd k ls rs (Ctx ((s, Set) :: gns) dns) (Cons2 s (Let1 f b) gtys, Cons2 ?as ?vs dtys) --(Cons2 s (Let1 f b) gtys, Cons2 s b dtys)
--        -> CoTerm ls rs (Ctx gns dns) (gtys, dtys) (Fix s f)

--    Out     : (sf, k : String) -> Cmd s {ls, rs} ((sf, s) :: g) d -> Match {ls, rs} g s d -- (Fix f)
--    MatNeg  : {op : Kind} -> Dual op k -> (s : Name) -> Cmd op {ls, rs} ((s, op)::g) d -> Match {ls, rs} k (Ctx g d)
--    MatDown : {op : Kind} -> Dual op k -> (s : Name) -> Cmd op {ls, rs} g ((s, op)::d) -> Match {ls, rs} k (Ctx g d)

{-
  public export
  0 Sub2 : {a, a', c : Ctx} -> Sub a a' d -> Ctx1 a -> Ctx1 a' -> Ctx1 c -> Type
  Sub2 s g g' d = {s : String} -> {0 k : Kind} -> Map1 s k g -> Value g' k d

  public export
  0 Stk2 : {a, b, b' : Ctx} -> Stk a b b' -> Ctx1 a -> Ctx1 b -> Ctx1 b' -> Type
  Stk2 s g d d' = {s : String} -> {0 k : Kind} -> Map1 s k d -> Match k (Ctx g d)'

  public export
  data BiEnv2 : BiEnv a a' b b' -> Ctx1 a -> Ctx1 a' -> Ctx1 b -> Ctx1 b' -> Type where
    Env2 : {env : Sub a a' b'} -> {stk : Stk a' b b'}
        -> Sub2 env g g' d' -> Stk2 stk g' d d'
        -> BiEnv2 (Env suba subb env stk) g g' d d'
