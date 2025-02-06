module ExpSubst.Polymorphic.Polar.TermTyped2

import ExpSubst.Polymorphic.Polar.Kind
import ExpSubst.Polymorphic.Polar.Raw
import ExpSubst.Polymorphic.Polar.Ctx
import Data.List.Elem
import ExpSubst.Polymorphic.Polar.Scoped2

-- Indexing by DoubleCtx

%hide Data.List1.infixr.(:::)
public export
data Ty : (Ctx, Kind, Ctx) -> Type where
  TVar   : {s : String} -> Map s k g -> Ty (g, k, d)
  Ten : Ty (g, k, d) -> Ty (g, k, d) -> Ty (g, k, d)
  Sum : Ty (g, k, d) -> Ty (g, k, d) -> Ty (g, k, d)
  One : Ty (g, k, d)
  Fix  : (s : String) -> Ty ((s, Set) :: g, Set, d) -> Ty (g, Set, d)
  Let1 : Ty ((s, Set) :: ls, k, rs) -> Ty (ls, k, rs) -> Ty (ls, k, rs)
  Exists : (s : String) -> Ty ((s, Set) :: g, k, d) -> Ty (g, Set, d)

public export
data TriangTypes : (g, d : Ctx) -> Ctx1 (String, Kind) (g, d) -> Type where
  Nil2 : TriangTypes [] [] []
  Cons2 : (s : String) -> Ty (g, k, d) -> TriangTypes g d ctx1 -> TriangTypes g d ((s, k) :: ctx1)
  ConsKL : (s : String) -> (k : Kind) -> TriangTypes g d ctx1 -> TriangTypes ((s, k) :: g) d ((s, k) ::< ctx1)
  ConsKR : (s : String) -> (k : Kind) -> TriangTypes g d ctx1 -> TriangTypes g ((s, k) :: d) ((s, k) ::> ctx1)


public export
DoubleTriangTypes : (ls, rs : Ctx) -> DoubleCtx (String, Kind) (ls, rs) -> Type
DoubleTriangTypes ls rs (g, d) = (TriangTypes ls rs g, TriangTypes ls rs d)

public export
snds : DoubleTriangTypes ls rs (g, d) -> TriangTypes ls rs d
snds (x, y) = y

nilD : DoubleTriangTypes [] [] ([], [])
nilD = (Nil2, Nil2)

consL : (s : String) -> Ty (g, k, d) -> DoubleTriangTypes g d (ctxl, ctxr) -> DoubleTriangTypes g d ((s, k) :: ctxl, ctxr)
consL s ty (ls, rs) = (Cons2 s ty ls, rs)

public export
DoubleNamedCtxs : (ls, rs : Ctx) -> DoubleCtx (String, Kind) (ls, rs) -> Type
DoubleNamedCtxs ls rs ctxs = (DoubleCtx (String, Kind) (ls, rs), DoubleTriangTypes ls rs ctxs)

-- will it work with just this, or do i need a triple with the type in the middle? (Ctx, Ty, Ctx)

mutual
  public export
  data Cmd : (k : Kind) -> (ls, rs : Ctx) -> {ctx : DoubleCtx (String, Kind) (ls, rs)}
          -> DoubleNamedCtxs ls rs ctx -> Type where
    C : {k : Kind} -> Term {ctx} ls rs (g, d) ty -> CoTerm {ctx} ls rs (g, d) ty -> Cmd {ctx} k ls rs (g, d)

  public export
  data Term : (ls, rs : Ctx) -> {ctx : DoubleCtx (String, Kind) (ls, rs)}
          -> DoubleNamedCtxs ls rs ctx -> Ty (ls, k, rs) -> Type where
    Val  : Value {ctx} ls rs (g, d) a -> Term {ctx} ls rs (g, d) a

    Mu   : {k : Kind} -> {ty : Ty (ls, (k, rs))} -> (s : String) -> Cmd {ctx=(ctxg, (s, k) :: ctxd)} k ls rs ((gns, (s, k) :: dns), (gtys, Cons2 s ty dtys))
        -> Term {ctx=(ctxg, ctxd), k} ls rs ((gns, dns), (gtys, dtys)) ty

  public export
  data Value : (ls, rs : Ctx) -> {ctx : DoubleCtx (String, Kind) (ls, rs)}
          -> DoubleNamedCtxs ls rs ctx -> Ty (ls, k, rs) -> Type where
--    Var  : IxElem a g -> Value g a d
    Pair : Value {ctx} ls rs (g, d) a -> Value {ctx} ls rs (g, d) b -> Value {ctx} ls rs (g, d) (Ten a b)
    Inl : Value {ctx} ls rs (g, d) x -> Value {ctx} ls rs (g, d) (Sum x y)
    Inr : Value {ctx} ls rs (g, d) y -> Value {ctx} ls rs (g, d) (Sum x y)
    Triv : Value {ctx} ls rs (g, d) One

    In   : (f : Ty ((fn, Set) :: ls, Set, rs)) -> Value {ctx} ls rs (g, d) (Let1 f (Fix fn f))
        -> Value {ctx} ls rs (g, d) (Fix fn f)

    Pack  : (a : Ty (ls, Set, rs)) -> (f : Ty ((fn, Set) :: ls, Set, rs))
        -> Value {ctx} ls rs (g, d) (Let1 f a) -> Value {ctx} ls rs (g, d) (Exists fn f)


  public export
  data CoTerm : (ls, rs : Ctx) -> {ctx : DoubleCtx (String, Kind) (ls, rs)}
          -> DoubleNamedCtxs ls rs ctx -> Ty (ls, k, rs) -> Type where
--    CoVar : IxElem a d -> CoTerm g a d
    Mut   : (s : String) -> Cmd {ctx=((s, Set) :: ctxg, ctxd)} k ls rs (((s, k) :: gns, dns), (Cons2 s ty gtys, dtys))
        -> CoTerm {ctx=(ctxg, ctxd)} ls rs ((gns, dns), (gtys, dtys)) ty

    -- basic version of Iter, might be wrong
    Iter  : Cmd {ctx=((s, Set) :: ctxg, ctxd)} k ls rs (((s, k) :: gns, dns), (Cons2 s (Let1 f b) gtys, dtys)) -> CoTerm {ctx=(ctxg, ctxd)} ls rs ((gns, dns), (gtys, dtys)) (Fix s f)

    -- Iter where the output is `a`, ie (f a -> a)
    Iter'  : Cmd {ctx=((s, Set) :: ctxg, (s, Set) :: ctxd)} k ls rs (((s, k) :: gns, dns), (Cons2 s (Let1 f b) gtys, Cons2 s b dtys)) -> CoTerm {ctx=(ctxg, ctxd)} ls rs ((gns, dns), (gtys, dtys)) (Fix s f)


--    Unpack  : {f : Ty ((fn, Set)::ls, Set, rs)} -> {dns : Ctx1 (String, Kind) (ls, rs)}
--            -> Cmd k ((s, Set) :: (ConsKL (fn, Set) gns), Cons2 s f (ConsL fn Set gtys)) (dns, dtys) -> CoTerm {ls, rs} (gns, gtys) (Exists fn f) (dns, dtys)
