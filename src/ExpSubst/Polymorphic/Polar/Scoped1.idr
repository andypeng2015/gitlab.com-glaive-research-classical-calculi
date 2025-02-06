module ExpSubst.Polymorphic.Polar.Scoped1

import ExpSubst.Polymorphic.Polar.Ty
import ExpSubst.Polymorphic.Polar.Kind

import Data.List.Elem

%hide Data.List1.infixr.(:::)

public export
data Ctx1 : (a : Type) -> (List a, List a) -> Type where
  Nil : Ctx1 a ([], [])
  (::) : a -> Ctx1 a (g, d) -> Ctx1 a (g, d)
  ConsKL : (k : a) -> Ctx1 a (g, d) -> Ctx1 a (k :: g, d)
  ConsKR : (k : a) -> Ctx1 a (g, d) -> Ctx1 a (g, k :: d)
-- TODO: The two contexts need to be connected, ls' needs to have the variables from ls...

mutual
  public export
  data Cmd : (k : Kind) -> Ctx1 (String, Kind) (ls, rs) -> Ctx1 (String, Kind) (ls', rs') -> Type where
    C   : Term {ls, rs} g k d -> Match {ls, rs} g k d -> Cmd {ls, rs} k g d

  public export
  data Term : Ctx1 (String, Kind) (ls, rs) -> Kind -> Ctx1 (String, Kind) (ls', rs') -> Type where
    Val : Value g k d -> Term g k d
    Mu  : (s : String) -> Cmd k {ls, rs} g ((s, k) :: d) -> Term {ls, rs} g k d

  public export
  data Value : Ctx1 (String, Kind) (ls, rs) -> Kind -> Ctx1 (String, Kind) (ls', rs') -> Type where
--    Var : {s : String} -> Map1 {ks} s k g -> Value {ls=ks, rs} g k d
    Pair  : Value g k d -> Value g k d -> Value g k d
    Inl   : Value g k d -> Value g k d
    Inr   : Value g k d -> Value g k d
    Triv : Value g k d
    In   :  Value g k d -> Value g k d

--    Lam : (s : Name) -> Value {ls, rs} ((s, k)::g) k d -> Value {ls, rs} g k d
--    Triv  : Value g k d
--    Neg  : {op : Kind} -> Dual op k -> Value g op d -> Value g k d
--    Down : {op : Kind} -> Dual op k -> Match g op d -> Value g k d
--    Pack  : (a : Ty ls k rs) ->
--      Value {ls, rs} g k d -> Value g k d

  public export
  data Match : Ctx1 (String, Kind) (ls, rs) -> Kind -> Ctx1 (String, Kind) (ls', rs') -> Type where
--    CoVar  : {s : String} -> Map1 {ks} s k d -> Match {ls, rs=ks} g k d
    Mut     : (s : Name) -> Cmd k {ls, rs} ((s, k)::g) d -> Match {ls, rs} g k d

--    MatP    : (sa, sb : Name) -> Cmd k {ls, rs} ((sa, k)::(sb, k)::g) d  -> Match {ls, rs} g k d
--    MatS    : (sa, sb : Name) -> Cmd k {ls, rs} ((sa, k)::g) d -> Cmd k {ls, rs} ((sb, k)::g) d -> Match {ls, rs} g k d
    Unpack  : (sf, k : String) -> Cmd s  ((sf, Set) :: (ConsKL (k, s) g)) d -> Match {ls=ls', rs=rs'} g s d

--    Out     : (sf, k : String) -> Cmd s {ls, rs} ((sf, s) :: g) d -> Match {ls, rs} g s d -- (Fix f)
--    MatNeg  : {op : Kind} -> Dual op k -> (s : Name) -> Cmd op {ls, rs} ((s, op)::g) d -> Match {ls, rs} g k d
--    MatDown : {op : Kind} -> Dual op k -> (s : Name) -> Cmd op {ls, rs} g ((s, op)::d) -> Match {ls, rs} g k d

{-
  public export
  0 Sub2 : {a, a', c : Ctx} -> Sub a a' d -> Ctx1 a -> Ctx1 a' -> Ctx1 c -> Type
  Sub2 s g g' d = {s : String} -> {0 k : Kind} -> Map1 s k g -> Value g' k d

  public export
  0 Stk2 : {a, b, b' : Ctx} -> Stk a b b' -> Ctx1 a -> Ctx1 b -> Ctx1 b' -> Type
  Stk2 s g d d' = {s : String} -> {0 k : Kind} -> Map1 s k d -> Match g k d'

  public export
  data BiEnv2 : BiEnv a a' b b' -> Ctx1 a -> Ctx1 a' -> Ctx1 b -> Ctx1 b' -> Type where
    Env2 : {env : Sub a a' b'} -> {stk : Stk a' b b'}
        -> Sub2 env g g' d' -> Stk2 stk g' d d'
        -> BiEnv2 (Env suba subb env stk) g g' d d'
