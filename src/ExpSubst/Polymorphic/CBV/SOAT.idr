module ExpSubst.Polymorphic.CBV.SOAT

import Ctxs.SubList
import Ctxs.Ctx1
import Ctxs.All2
import ExpSubst.Polymorphic.CBV.Ty
import ExpSubst.Polymorphic.CBV.Raw
import ExpSubst.Polymorphic.CBV.Ctx

%hide Data.List1.infixr.(:::)

mutual
  public export
  data Cmd : {k : HCtx n m} -> Ctx2 {n, m} k -> (Ctx1 n, Ctx1 m) -> Type where
    C : Term ctx2 g d -> CoTerm ctx2 g d -> Cmd ctx2 (g, d)
    VarC : Elem1 (g, d) ctx2 -> Cmd ctx2 (g, d)
--    C' : {0 k : HCtx n m} -> {0 suba : IsSubList nl n} -> {0 subb : IsSubList mr m}
--      -> IsSubCtx1 suba gr g -> IsSubCtx1 subb dl d
--      -> Term ctx2 g dl -> CoTerm ctx2 gr d -> Cmd ctx2 (g, d)

  public export
  data Term : Ctx2 {n, m} k -> Ctx1 n -> Ctx1 m -> Type where
    Val  : Value {k} g d -> Term {k} ctx2 g d
    Mu   : (s : String) -> (a : Ty n m)
      -> Cmd {n, m} ctx2 (g, s :: d) -> Term {n, m} ctx2 g d

  public export
  data Value : {0 k : HCtx n m} -> Ctx1 n -> Ctx1 m -> Type where
    Var : {0 k : HCtx n m}
      -> {s : String} -> Elem1 {ks=n} s g -> Value {k} {n} g d
    Triv : Value g d

  public export
  data CoTerm : {0 k : HCtx n m} -> Ctx2 {n, m} k -> Ctx1 n -> Ctx1 m -> Type where
    CoVar : {0 k : HCtx n m} -> {0 ctx2 : Ctx1 (Ctx1 n, Ctx1 m) k}
        -> {s : String} -> Elem1 {ks=m} s d -> CoTerm {k} ctx2 {m} g d
    Mut   : (sa : String) -> (a : Ty n m) -> Cmd {n, m} ctx2 (sa :: g, d) -> CoTerm ctx2 g d

  public export
  0 Sub2 : {a, a', c : Ctx} -> {0 k : HCtx a' c} -> Sub a a' d -> Ctx1 a -> Ctx1 a' -> Ctx1 c -> Type
  Sub2 s g g' d = {s : String} -> Elem1 s g -> Value {k} g' d

  public export
  0 Stk2 : {a, b, b' : Ctx} -> {0 k : HCtx a b'} -> Ctx2 {n=a, m=b'} k -> Stk a b b' -> Ctx1 a -> Ctx1 b -> Ctx1 b' -> Type
  Stk2 ctx2 s g d d' = {s : String} -> Elem1 s d -> CoTerm ctx2 g d'

  public export
  data BiEnv2 : BiEnv a a' b b' -> Ctx1 a -> Ctx1 a' -> Ctx1 b -> Ctx1 b' -> Type where
    Env2 :{al : Ctx} -> {gr : Ctx1 al} -> {suba : IsSubList al a'} -> {subb : IsSubList br b'} -> {env : Sub a a' br}
      -> {0 k : List (Ctx1 String al, Ctx1 String b')}
      -> {0 ctx2 : Ctx1 (Ctx1 al, Ctx1 b') k} -> {stk : Stk al b b'}
      -> IsSubCtx1 suba gr g' -> IsSubCtx1 subb dl d' -> Sub2 env g g' dl -> Stk2 ctx2 stk gr d d'
      -> BiEnv2 (Env suba subb env stk) g g' d d'


--reduce : Cmd ctx2 (g, d) -> All2 (Cmd ctx2) ctx2 -> Run (Cmd ctx2 (g, d))
--reduce (VarC el) env = Ok $ indexAll2 el env
----  reduce (C (Mu _ _  c)       e ) env = Ok $ ?cosubst1 c e
----  reduce (C (Val  v) (Mut  _ _ c)) env = Ok $ ?subst1 c v
--reduce _ _ = Stop




{-
namespace ValIsIndexed
  Ctx2 : {n, m : Ctx} -> HCtx n m -> Type
  Ctx2 c = Ctx1 (Ctx1 n, Ctx1 m) c

  mutual
    data Cmd : {k : HCtx n m} -> Ctx2 {n, m} k -> (Ctx1 n, Ctx m) -> Type where
      C : Term ctx2 g d -> CoTerm ctx2 g d -> Cmd ctx2 (g, d)
      VarC : Elem1 (g, d) ctx2 -> Cmd ctx2 (g, d)

    data Term : Ctx2 {n, m} k -> Ctx n -> Ctx m -> Type where
      Val  : Value ctx2 g d -> Term ctx2 g d
--      Mu   : {n : Ctx} -> {g : Ctx n} -> (s : String) -> (a : Ty n m)
--        -> Cmd {n, m} ctx2 (g, s :: d) -> Term {n, m} ctx2 g d

    data Value : {0 k : HCtx n m} -> Ctx2 {n, m} k -> Ctx n -> Ctx m -> Type where
      Var : {0 k : HCtx n m}  -> {0 ctx2 : Ctx1 (Ctx n, Ctx m) k}
        -> {s : String} -> Elem1 {ks=n} s g -> Value {n} ctx2 g d

    data CoTerm : {0 k : HCtx n m} -> Ctx2 {n, m} k -> Ctx n -> Ctx m -> Type where
      CoVar : {0 k : HCtx n m}
          -> {0 ctx2 : Ctx1 (Ctx n, Ctx m) k}
          -> {s : String} -> Elem1 {ks=m} s d -> CoTerm {k} ctx2 {m} g d
      Mut   : (sa : String) -> (a : Ty n m) -> Cmd ctx2 {n, m} (sa :: g, d) -> CoTerm ctx2 g d

    0 Sub2 : {a, a', c : Ctx} -> {0 k : List (Ctx1 String a', Ctx1 String c)} -> Ctx2 {n=a', m=c} k -> Sub a a' d -> Ctx a -> Ctx a' -> Ctx c -> Type
    Sub2 ctx2 s g g' d = {s : String} -> Elem1 s g -> Value ctx2 g' d

    0 Stk2 : {a, b, b' : Ctx} -> {0 k : List (Ctx1 String a, Ctx1 String b')} -> Ctx2 {n=a, m=b'} k -> Stk a b b' -> Ctx a -> Ctx b -> Ctx b' -> Type
    Stk2 ctx2 s g d d' = {s : String} -> Elem1 s d -> CoTerm ctx2 g d'

    data BiEnv2 : BiEnv a a' b b' -> Ctx a -> Ctx a' -> Ctx b -> Ctx b' -> Type where
--      Env2 :{al : Ctx} -> {gr : Ctx al} -> {suba : IsSubList al a'} -> {subb : IsSubList br b'} -> {env : Sub a a' br}
--        -> {0 k : List (Ctx1 String a', Ctx1 String b')}
--        -> {0 ctx2 : Ctx1 (Ctx a', Ctx b') k} -> {stk : Stk a' b b'}
--        -> IsSubCtx1 suba gr g' -> IsSubCtx1 subb dl d' -> Sub2 ctx2 env g g' d' -> Stk2 ctx2 stk g' d d'
--        -> BiEnv2 (Env suba subb env stk) g g' d d'


namespace NoTyCtx
  Ctx2 : List (Ctx1 String [], Ctx1 String []) -> Type
  Ctx2 c = Ctx1 (Ctx [], Ctx []) c

  mutual
    data Cmd : Ctx2 k -> (Ctx n, Ctx m) -> Type where
      C : Term ctx2 g d -> CoTerm ctx2 g d -> Cmd ctx2 (g, d)
      Var2 : Elem1 (g, d) ctx2 -> Cmd ctx2 (g, d)

    data Term : Ctx2 k -> Ctx n -> Ctx m -> Type where
      Val  : Value g d -> Term ctx2 g d
      Mu   : {n : Ctx} -> {g : Ctx n} -> (s : String) -> (a : Ty n m)
        -> Cmd {n, m} ctx2 (g, s :: d) -> Term ctx2 g d

    data Value : Ctx n -> Ctx m -> Type where
      Var : {s : String} -> Elem1 {ks} s g -> Value {n=ks} g d

    data CoTerm : Ctx2 k -> Ctx n -> Ctx m -> Type where
      CoVar : {s : String} -> Elem1 {ks} s d -> CoTerm ctx2 {m=ks} g d
      Mut   : (sa : String) -> (a : Ty n m) -> Cmd ctx2 {n, m} (sa :: g, d) -> CoTerm ctx2 g d

    0 Sub2 : {a, a', c : Ctx} -> Sub a a' d -> Ctx a -> Ctx a' -> Ctx c -> Type
    Sub2 s g g' d = {s : String} -> Elem1 s g -> Value g' d

    0 Stk2 : {a, b, b' : Ctx} -> Ctx2 k -> Stk a b b' -> Ctx a -> Ctx b -> Ctx b' -> Type
    Stk2 ctx2 s g d d' = {s : String} -> Elem1 s d -> CoTerm ctx2 g d'

    data BiEnv2 : BiEnv a a' b b' -> Ctx a -> Ctx a' -> Ctx b -> Ctx b' -> Type where
      Env2 : {al : Ctx} -> {gr : Ctx al} -> {suba : IsSubList al a'} -> {subb : IsSubList br b'} -> {env : Sub a a' br}
        -> {stk : Stk al b b'}
        -> IsSubCtx1 suba gr g' -> IsSubCtx1 subb dl d' -> Sub2 env g g' dl -> Stk2 ctx2 stk gr d d'
        -> BiEnv2 (Env suba subb env stk) g g' d d'


  reduce : Cmd ctx2 (g, d) -> All2 (Cmd ctx2) ctx2 -> Run (Cmd ctx2 (g, d))
  reduce (Var2 el) env = Ok $ indexAll2 el env
  reduce (C (Mu _ _  c)       e ) env  = Ok $ ?cosubst1 c e
  reduce (C (Val  v) (Mut  _ _ c)) env = Ok $ ?subst1 c v
  reduce _ _ = Stop
