module ExpSubst.Polymorphic.Polar.Scoped2

import ExpSubst.Polymorphic.Polar.Ty
import ExpSubst.Polymorphic.Polar.Kind

import Data.List.Elem
import ExpSubst.Polymorphic.Polar.Ctx


%hide Data.List1.infixr.(:::)

export infixr 5 ::>
export infixr 5 ::<

-- Version where the second context has the type variables from the first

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
DoubleCtx : (a : Type) -> (List a, List a) -> Type
DoubleCtx a (ls, rs) = (Ctx1 a (ls, rs), Ctx1 a (ls, rs))

public export
nilD : DoubleCtx a ([], [])
nilD = (Nil, Nil)

public export
consL : a -> DoubleCtx a (ls, rs) -> DoubleCtx a (ls, rs)
consL a (g, d) = (a::g, d)

public export
consR : a -> DoubleCtx a (ls, rs) -> DoubleCtx a (ls, rs)
consR a (g, d) = (g, a::d)

public export
consKL' : (k : a) -> DoubleCtx a (ls, rs) -> DoubleCtx a (k :: ls, rs)
consKL' a (g, d) = (a ::< g, a ::< d)

public export
consKR' : (k : a) -> DoubleCtx a (ls, rs) -> DoubleCtx a (ls, k::rs)
consKR' a (g, d) = (a ::> g, a ::> d)

mutual
  public export
  data Cmd : (k : Kind) -> DoubleCtx (String, Kind) (ls, rs) -> Type where
    C   : Term {ls, rs} k (g, d) -> Match {ls, rs} k (g, d) -> Cmd {ls, rs} k (g, d)

  public export
  data Term : (k : Kind) -> DoubleCtx (String, Kind) (ls, rs) -> Type where
    Val : Value k (g, d) -> Term k (g, d)
    Mu  : (s : String) -> Cmd {ls, rs} k  (g, ((s, k) :: d)) -> Term {ls, rs} k (g, d)

  public export
  data Value : (k : Kind) -> DoubleCtx (String, Kind) (ls, rs) -> Type where
--    Var : {s : String} -> Map1 {ks} s k g -> Value {ls=ks, rs} k (g, d)
    Pair  : Value k (g, d) -> Value k (g, d) -> Value k (g, d)
    Inl   : Value k (g, d) -> Value k (g, d)
    Inr   : Value k (g, d) -> Value k (g, d)
    Triv : Value k (g, d)
    In   :  Value k (g, d) -> Value k (g, d)
    Pack  : (a : Ty ls k rs) -> Value k (g, d) -> Value k (g, d)

--    Neg  : {op : Kind} -> Dual op k -> Value g op d -> Value k (g, d)
--    Down : {op : Kind} -> Dual op k -> Match g op d -> Value k (g, d)


  public export
  data Match : (k : Kind) -> DoubleCtx (String, Kind) (ls, rs) -> Type where
--    CoVar  : {s : String} -> Map1 {ks} s k d -> Match {ls, rs=ks} k (g, d)
    Mut     : (s : Name) -> Cmd k {ls, rs} ((s, k)::g, d) -> Match {ls, rs} k (g, d)

    MatP    : (sa, sb : Name) -> Cmd k {ls, rs} ((consL (sa, k) (consL (sb, k) (g, d))))  -> Match {ls, rs} k (g, d)
--    MatS    : (sa, sb : Name) -> Cmd k {ls, rs} ((sa, k)::g) d -> Cmd k {ls, rs} ((sb, k)::g) d -> Match {ls, rs} k (g, d)
    Unpack  : (sf, sk : String) -> Cmd {ls=(sk, k)::ls, rs} k (consL (sf, k) (consKL' (sk, k) (g, d))) -> Match {ls, rs} k (g, d)
--    Unpack  : (sf, sk : String) -> Cmd {ls, rs} k ((Set, sf) :: ((k, s) ::< g), d) -> Match {ls, rs} k (g, d)

--    Out     : (sf, k : String) -> Cmd s {ls, rs} ((sf, s) :: g) d -> Match {ls, rs} g s d -- (Fix f)
--    MatNeg  : {op : Kind} -> Dual op k -> (s : Name) -> Cmd op {ls, rs} ((s, op)::g) d -> Match {ls, rs} k (g, d)
--    MatDown : {op : Kind} -> Dual op k -> (s : Name) -> Cmd op {ls, rs} g ((s, op)::d) -> Match {ls, rs} k (g, d)

{-
  public export
  0 Sub2 : {a, a', c : Ctx} -> Sub a a' d -> Ctx1 a -> Ctx1 a' -> Ctx1 c -> Type
  Sub2 s g g' d = {s : String} -> {0 k : Kind} -> Map1 s k g -> Value g' k d

  public export
  0 Stk2 : {a, b, b' : Ctx} -> Stk a b b' -> Ctx1 a -> Ctx1 b -> Ctx1 b' -> Type
  Stk2 s g d d' = {s : String} -> {0 k : Kind} -> Map1 s k d -> Match k (g, d)'

  public export
  data BiEnv2 : BiEnv a a' b b' -> Ctx1 a -> Ctx1 a' -> Ctx1 b -> Ctx1 b' -> Type where
    Env2 : {env : Sub a a' b'} -> {stk : Stk a' b b'}
        -> Sub2 env g g' d' -> Stk2 stk g' d d'
        -> BiEnv2 (Env suba subb env stk) g g' d d'
