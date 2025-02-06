module ExpSubst.Polymorphic.Polar.TermTyped

import ExpSubst.Polymorphic.Polar.Kind
import ExpSubst.Polymorphic.Polar.Raw
import ExpSubst.Polymorphic.Polar.Ctx
import Data.List.Elem

-- TriangTypes takes one context
-- Doesn't work

%hide Data.List1.infixr.(:::)
data Ty : (Ctx, Kind, Ctx) -> Type where
  TVar   : {s : String} -> Map s k g -> Ty (g, k, d)
  Ten : Ty (g, k, d) -> Ty (g, k, d) -> Ty (g, k, d)
  Sum : Ty (g, k, d) -> Ty (g, k, d) -> Ty (g, k, d)

-- Version which is indexed by one context, g
namespace Single
  data Ctx1 : (a : Type) -> List a -> Type where
    Nil : Ctx1 a []
    (::) : a -> Ctx1 a g -> Ctx1 a g
    (:::) : (k : a) -> Ctx1 a g -> Ctx1 a (k :: g)

  data TriangTypes : (n : List (String, Kind)) -> Ctx1 (String, Kind) n -> Type where
    Nil2 : TriangTypes [] []
    Cons2 : (s : String) -> Ty (g, k, d) -> TriangTypes g ctx1 -> TriangTypes g ((s, k) :: ctx1)
    ConsK2 : (s : String) -> (k : Kind) -> TriangTypes g ctx1 -> TriangTypes ((s, k) :: g) ((s, k) ::: ctx1)

-- What about two lists that get extended simultaneously?

  NamedCtxs : (ks : List (String, Kind)) -> Ctx1 (String, Kind) ks -> Type
  NamedCtxs ks ctxs = (Ctx1 (String, Kind) ks, TriangTypes ks ctxs)

  mutual
    data Cmd : NamedCtxs n ns -> NamedCtxs m ms -> Type where
      C : {ty : Ty (a, b)} -> Term {ns, ms} g ty d -> CoTerm {ns, ms} g ty d -> Cmd {ns, ms} g d

    data Term : NamedCtxs n ns -> Ty (a, b) -> NamedCtxs m ms -> Type where
      Val  : Value g a d -> Term g a d
-- hm, d is not mentioned in TriangTypes
--      Mu   : (s : String) -> {ty : Ty (n, k, m)}
--          -> Cmd {n, m = (s, k) :: m} g ((s, k)::dns, Cons2 s ty dtys) -> Term {ns, ms, n, m} g ty (dns, ?dtys')
--          -> Cmd {n, m=S m, ns, ms=((a, k, b)::ms)} g (s::dns, ty::dtys) -> Term {ns, ms, n, m} g ty (dns, dtys)

    data Value : NamedCtxs n ns -> Ty (a, b) -> NamedCtxs m ms ->  Type where
  --    Var  : IxElem a g -> Value g a d
      Pair : Value g a d -> Value g b d -> Value g (Ten a b) d
--      Inl : {x, y : Ty (a, b)} -> Value {ns, ms} g x d -> Value {ns, ms} g (Sum x y) d
--      Inr : {x, y : Ty (a, b)} -> Value {ns, ms} g y d -> Value {ns, ms} g (Sum x y) d
--      Triv : Value g One d
--      In   : {f : Ty (s :: n, m)} -> Value {ns, ms} g (?subst1t' f (Fix f)) d  -> Value {ns, ms} g (Fix f) d

    data CoTerm :  NamedCtxs n ns -> Ty (a, b) -> NamedCtxs m ms -> Type where
  --    CoVar : IxElem a d -> CoTerm g a d
      Mut   : (s : String) -> {ty : Ty (n, k, m)} -> Cmd {m, ns=(s,k)::ns, ms} ((s,k)::gns, Cons2 s ty gtys) d -> CoTerm {n, m, ns, ms} (gns, gtys) ty d
  --    MatP  : (sa, sb : String) -> {x, y : Ty (a, b)} -> Cmd (x :: y :: g) d -> CoTerm g (Ten x y) d
  --    MatS  : (sa, sb : String) -> {x, y : Ty (a, b)} -> Cmd (x::g) d -> Cmd (y::g) d -> CoTerm g (Sum x y) d
  --    Out   : Cmd ((?subst1t f (Fix f)) :: g) d -> CoTerm g (Fix f) d


-- Version which is indexed by two contexts, g and d
-- Feels weird... But will keep it around in case I need it
namespace Double
  data Ctx1 : (a : Type) -> (List a, List a) -> Type where
    Nil : Ctx1 a ([], [])
    (::) : a -> Ctx1 a (g, d) -> Ctx1 a (g, d)
    ConsKL : (k : a) -> Ctx1 a (g, d) -> Ctx1 a (k :: g, d)
    ConsKR : (k : a) -> Ctx1 a (g, d) -> Ctx1 a (g, k :: d)

  data TriangTypes : (g, d : List (String, Kind)) -> Ctx1 (String, Kind) (g, d)  -> Type where
    Nil2 : TriangTypes [] [] []
    Cons2 : (s : String) -> Ty (g, k, d) -> TriangTypes g d ctx1 -> TriangTypes g d ((s, k) :: ctx1)
    ConsL : (s : String) -> (k : Kind) -> TriangTypes g d ctx1 -> TriangTypes ((s, k) :: g) d (ConsKL (s, k) ctx1)
    ConsR : (s : String) -> (k : Kind) -> TriangTypes g d ctx1 -> TriangTypes g ((s, k) :: d) (ConsKR (s, k) ctx1)

  NamedCtxs : (ls, rs : List (String, Kind)) -> Ctx1 (String, Kind) (ls, rs) -> Type
  NamedCtxs ls rs ctxs = (Ctx1 (String, Kind) (ls, rs), TriangTypes ls rs ctxs)

  mutual
    public export
    data Cmd : NamedCtxs ls rs g -> NamedCtxs ls rs d -> Type where
      C : {ty : Ty (ls, k, rs)} -> Term {ls, rs} g ty d -> CoTerm {ls, rs} g ty d -> Cmd {ls, rs} g d

    public export
    data Term : NamedCtxs ls rs g -> Ty (ls, k, rs) -> NamedCtxs ls rs d -> Type where
      Val  : Value g a d -> Term g a d
-- hm, d is not mentioned in TriangTypes
--      Mu   : (s : String) -> {ty : Ty (n, k, m)}
--          -> Cmd {n, m = (s, k) :: m} g ((s, k)::dns, Cons2 s ty dtys) -> Term {ns, ms, n, m} g ty (dns, ?dtys')
--          -> Cmd {n, m=S m, ns, ms=((a, k, b)::ms)} g (s::dns, ty::dtys) -> Term {ns, ms, n, m} g ty (dns, dtys)

    public export
    data Value : NamedCtxs ls rs g -> Ty (ls, k, rs) -> NamedCtxs ls rs d -> Type where
  --    Var  : IxElem a g -> Value g a d
      Pair : Value g a d -> Value g b d -> Value g (Ten a b) d
--      Inl : {x, y : Ty (a, b)} -> Value {ns, ms} g x d -> Value {ns, ms} g (Sum x y) d
--      Inr : {x, y : Ty (a, b)} -> Value {ns, ms} g y d -> Value {ns, ms} g (Sum x y) d
--      Triv : Value g One d
--      In   : {f : Ty (s :: n, m)} -> Value {ns, ms} g (?subst1t' f (Fix f)) d  -> Value {ns, ms} g (Fix f) d

    public export
    data CoTerm : NamedCtxs ls rs g -> Ty (ls, k, rs) -> NamedCtxs ls rs g -> Type where
  --    CoVar : IxElem a d -> CoTerm g a d
      Mut   : (s : String) -> {ty : Ty (ls, k, rs)}
          -> Cmd {ls, rs} ((s, k) :: gns, Cons2 s ty gtys) d -> CoTerm (gns, gtys) ty d
