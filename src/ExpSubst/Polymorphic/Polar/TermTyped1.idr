module ExpSubst.Polymorphic.Polar.TermTyped1

import ExpSubst.Polymorphic.Polar.Kind
import ExpSubst.Polymorphic.Polar.Raw
import ExpSubst.Polymorphic.Polar.Ctx
import Data.List.Elem
import ExpSubst.Polymorphic.Polar.Scoped1

-- TriangTypes takes two contexts
-- Almost works, but need type-variable propagation between contexts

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
data TriangTypes : (g, d : Ctx) -> Ctx1 (String, Kind) (g, d)  -> Type where
  Nil2 : TriangTypes [] [] []
  Cons2 : (s : String) -> Ty (g, k, d) -> TriangTypes g d ctx1 -> TriangTypes g d ((s, k) :: ctx1)
  ConsL : (s : String) -> (k : Kind) -> TriangTypes g d ctx1 -> TriangTypes ((s, k) :: g) d (ConsKL (s, k) ctx1)
  ConsR : (s : String) -> (k : Kind) -> TriangTypes g d ctx1 -> TriangTypes g ((s, k) :: d) (ConsKR (s, k) ctx1)

public export
-- Save this, it's not general enough for system-l, but would work for SystemF
NamedCtxs : (ls, rs : Ctx) -> Ctx1 (String, Kind) (ls, rs) -> Type
NamedCtxs ls rs ctxs = (Ctx1 (String, Kind) (ls, rs), TriangTypes ls rs ctxs)

mutual
  public export
  data Cmd : (k : Kind) -> NamedCtxs ls rs g -> NamedCtxs ls' rs' d -> Type where
    C : {k : Kind} -> {ty : Ty (ls, k, rs)} -> Term {ls, rs} g ty d -> CoTerm {ls, rs} g ty d -> Cmd {ls, rs} k g d

  public export
  data Term : NamedCtxs ls rs g -> Ty (ls', k, rs') -> NamedCtxs ls' rs' d -> Type where
    Val  : Value g a d -> Term g a d
    Mu   : (s : String) -> {ty : Ty (ls, k, rs)} -> {g : Ctx1 (String, Kind) (ls, rs)}
        -> Cmd {ls, rs} k g ((s, k) :: dns, Cons2 s ty dtys) -> Term g ty (dns, dtys)

  public export
  data Value : NamedCtxs ls rs g -> Ty (ls', k, rs') -> NamedCtxs ls rs d -> Type where
--    Var  : IxElem a g -> Value g a d
    Pair : Value g a d -> Value g b d -> Value g (Ten a b) d
    Inl : Value g x d -> Value g (Sum x y) d
    Inr : Value g y d -> Value g (Sum x y) d
    Triv : Value g One d
    In   : (f : Ty ((fn, Set) :: ls, Set, rs)) -> Value {ls, rs} g (Let1 f (Fix fn f)) d -> Value g (Fix fn f) d
    Pack  : (a : Ty (ls, Set, rs)) -> (f : Ty ((fn, Set) :: ls, Set, rs))
      -> Value g (Let1 f a) d  -> Value g (Exists fn f) d


  public export
  data CoTerm : NamedCtxs ls rs g -> Ty (ls, k, rs) -> NamedCtxs ls' rs' d -> Type where
--    CoVar : IxElem a d -> CoTerm g a d
--    Mut   : (s : String) -> {ty : Ty (ls, k, rs)}
--        -> Cmd {ls, rs} k ((s, k) :: gns, Cons2 s ty gtys) d -> CoTerm (gns, gtys) ty d
    Iter  : Cmd {ls, rs} k ((s, Set) :: gns, Cons2 s (Let1 f b) gtys) d -> CoTerm {ls, rs} (gns, gtys) (Fix s f) d

    Iter' : Cmd {ls, rs} k ((s, Set) :: gns, Cons2 s (Let1 f b) gtys) ((s, Set)::dns, Cons2 s b dtys) -> CoTerm (gns, gtys) (Fix s f) (dns, dtys)

    Unpack  : {f : Ty ((fn, Set)::ls, Set, rs)} -> {dns : Ctx1 (String, Kind) (ls, rs)}
            -> Cmd k ((s, Set) :: (ConsKL (fn, Set) gns), Cons2 s f (ConsL fn Set gtys)) (dns, dtys) -> CoTerm {ls, rs} (gns, gtys) (Exists fn f) (dns, dtys)
