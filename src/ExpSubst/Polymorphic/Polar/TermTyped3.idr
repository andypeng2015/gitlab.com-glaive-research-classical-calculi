module ExpSubst.Polymorphic.Polar.TermTyped3

import ExpSubst.Polymorphic.Polar.Kind
import ExpSubst.Polymorphic.Polar.Raw
import ExpSubst.Polymorphic.Polar.Ctx
import Data.List.Elem
import ExpSubst.Polymorphic.Polar.Scoped3

-- Remove redundant DoubleCtx, and use records

%hide Data.List1.infixr.(:::)
public export
data Ty : (Ctx, Kind, Ctx) -> Type where
  TVar   : {s : String} -> Map s k g -> Ty (g, k, d)
  Ten : Ty (g, k, d) -> Ty (g, k, d) -> Ty (g, k, d)
  Sum : Ty (g, k, d) -> Ty (g, k, d) -> Ty (g, k, d)
  One : Ty (g, k, d)
  Fix  : (s : String) -> Ty ((s, Set) :: g, Set, d) -> Ty (g, Set, d)
  Let1 : Ty ((s, a) :: ls, k, rs) -> Ty (ls, a, rs) -> Ty (ls, k, rs)

  Exists : (s : String) -> Ty ((s, Set) :: g, k, d) -> Ty (g, Set, d)
  Pi : (s : String) -> (a : Kind) -> Ty ((s, a) :: ls, Set, rs) -> Ty (ls, Set, rs)
  SigmaTen : (s : String) -> (a : Kind) -> Ty ((s, a) :: ls, Set, rs) -> Ty (ls, Set, rs)
  SigmaTimes : (s : String) -> (a : Kind) -> Ty (ls, Op, (s, a) :: rs) -> Ty (ls, Op, rs)


public export
data TriangTypes : (g, d : Ctx) -> Ctx1 (String, Kind) (g, d) -> Type where
  Nil2 : TriangTypes [] [] []
  Cons2 : (s : String) -> Ty (g, k, d) -> TriangTypes g d ctx1 -> TriangTypes g d ((s, k) :: ctx1)
  ConsKL : (s : String) -> (k : Kind) -> TriangTypes g d ctx1 -> TriangTypes ((s, k) :: g) d ((s, k) ::< ctx1)
  ConsKR : (s : String) -> (k : Kind) -> TriangTypes g d ctx1 -> TriangTypes g ((s, k) :: d) ((s, k) ::> ctx1)


public export
DoubleTriangTypes : (ls, rs : Ctx) -> DoubleCtx ls rs -> Type
DoubleTriangTypes ls rs (Ctx g d) = (TriangTypes ls rs g, TriangTypes ls rs d)

--public export
--snds : DoubleTriangTypes ls rs (g, d) -> TriangTypes ls rs d
--snds (x, y) = y
--
--nilD : DoubleTriangTypes [] [] ([], [])
--nilD = (Nil2, Nil2)
--
consLT : (s : String) -> Ty (ls, k, rs) -> DoubleTriangTypes ls rs (Ctx g d) -> DoubleTriangTypes ls rs (Ctx ((s, k) :: g) d)
consLT s ty (ls, rs) = (Cons2 s ty ls, rs)

consRT : (s : String) -> Ty (ls, k, rs) -> DoubleTriangTypes ls rs (Ctx g d) -> DoubleTriangTypes ls rs (Ctx g ((s, k) :: d))
consRT s ty (ls, rs) = (ls, Cons2 s ty rs)

consKL' : (k : (String, Kind)) -> DoubleTriangTypes ls rs (Ctx g d) -> DoubleTriangTypes (k :: ls) rs (Ctx (k ::< g) (k ::< d)) --DoubleTriangTypes (k::ls) rs (Ctx g' d)
consKL' (s, k) (g, d) = (ConsKL s k g, ConsKL s k d)

-- will it work with just this, or do i need a triple with the type in the middle? (Ctx, Ty, Ctx)

-- TODO: keep 'ctx' in the index but use doubletriangtypes
mutual
  public export
  data Cmd : (k : Kind) -> (ls, rs : Ctx) -> (ctx : DoubleCtx ls rs)
          -> DoubleTriangTypes ls rs ctx -> Type where
    C : {k : Kind} -> {ty : Ty (ls, k, rs)} -> Term {k} ls rs (Ctx g d) rec ty -> CoTerm {k} ls rs (Ctx g d) rec ty -> Cmd k ls rs (Ctx g d) rec

  public export
  data Term : (ls, rs : Ctx) -> (ctx : DoubleCtx ls rs)
          -> DoubleTriangTypes ls rs ctx -> Ty (ls, k, rs) -> Type where
    Val  : Value ls rs (Ctx g d) (gs, ds) a -> Term ls rs (Ctx g d) (gs, ds) a

    Mu   : {k : Kind} -> {ty : Ty (ls, (k, rs))} -> (s : String)
        -> Cmd k ls rs (Ctx gns ((s, k) :: dns)) (gtys, Cons2 s ty dtys)
        -> Term {k} ls rs (Ctx gns dns) (gtys, dtys) ty

  public export
  data Value : (ls, rs : Ctx) -> (ctx : DoubleCtx ls rs)
          -> DoubleTriangTypes ls rs ctx -> Ty (ls, k, rs) -> Type where
--    Var  : IxElem a g -> Value g a d
    Pair : Value ls rs (Ctx g d) (gs, ds) a -> Value ls rs (Ctx g d) (gs, ds) b -> Value ls rs (Ctx g d) (gs, ds) (Ten a b)
    Inl : Value ls rs (Ctx g d) (gs, ds) x -> Value ls rs (Ctx g d) (gs, ds) (Sum x y)
    Inr : Value ls rs (Ctx g d) (gs, ds) y -> Value ls rs (Ctx g d) (gs, ds) (Sum x y)
    Triv : Value ls rs (Ctx g d) (gs, ds) One

    In   : (f : Ty ((fn, Set) :: ls, Set, rs)) -> Value ls rs (Ctx g d) rec (Let1 f (Fix fn f))
        -> Value ls rs (Ctx g d) rec (Fix fn f)

    Pack  : (a : Ty (ls, Set, rs)) -> (f : Ty ((fn, Set) :: ls, Set, rs))
        -> Value ls rs (Ctx g d) rec (Let1 f a) -> Value ls rs (Ctx g d) rec (Exists fn f)

    DLam : Cmd Set ((sk, a) :: ls) rs (consR (nb, Set) $ consKL' (sk, a) (Ctx gns dns)) (consRT nb tyb $ consKL' (sk, a) rec)
        -> Value ls rs (Ctx gns dns) rec (Pi sk a tyb)

    DepTen : (s : String) -> (tya : Ty (ls, a, rs)) -> {b : Ty ((s, a) :: ls, Set, rs)}
            -> Value ls rs (Ctx g d) rec (Let1 b tya)
            -> Value ls rs (Ctx g d) rec (SigmaTen s a b)
--    CoMatchWith : (ty : Ty (ls, a, (a::rs))) -> Cmd ls rs ()
                  --^actually a ty-command
--    DCoMatch : DerivCmd (ctx ::> a) c1 -> DerivCmd (ctx ::> (subst1 (Mu c1) b)) c2
--      -> DerivTerm ctx (CoMatchSigmaN c1 c2) (SigmaN a b)

  public export
  data CoTerm : (ls, rs : Ctx) -> (ctx : DoubleCtx ls rs)
          -> DoubleTriangTypes ls rs ctx -> Ty (ls, k, rs) -> Type where
--    CoVar : IxElem a d -> CoTerm g a d
    Mut   : (s : String) -> Cmd k ls rs (Ctx ((s, k) :: gns) dns) (Cons2 s ty gtys, dtys)
        -> CoTerm ls rs (Ctx gns dns) (gtys, dtys) ty

    -- basic version of Iter, might be wrong
    Iter  : Cmd k ls rs (Ctx ((s, Set) :: gns) dns) (Cons2 s (Let1 f b) gtys, dtys)
        -> CoTerm ls rs (Ctx gns dns) (gtys, dtys) (Fix s f)

    -- Iter where the output is `a`, ie (f a -> a)
    IterAlg  : Cmd k ls rs (Ctx ((s, Set) :: gns) ((s, Set) :: dns)) (Cons2 s (Let1 f b) gtys, Cons2 s b dtys)
        -> CoTerm ls rs (Ctx gns dns) (gtys, dtys) (Fix s f)

    Unpack  : {f : Ty ((fn, Set)::ls, Set, rs)}
            -> Cmd k ((fn, Set) :: ls) rs (consL (fn, Set) (consKL' (fn, Set) (Ctx gns dns))) (consLT fn f (consKL' (fn, Set) (gtys, dtys)))
            -> CoTerm ls rs (Ctx gns dns) (gtys, dtys) (Exists fn f)

    MatchSigmaTen : Cmd k ((na, a) :: ls) rs ((consL (nb, Set) (consKL' (na, a) (Ctx gns dns)))) (consLT nb fs (consKL' (na, a) (gtys, dtys)))
                -> CoTerm ls rs (Ctx gns dns) (gtys, dtys) (SigmaTen na a fs)

    DApp : Ty (ls, a, rs) -> CoTerm ls rs ctx rec (Let1 {s} t b) -> CoTerm ls rs ctx rec (Pi s a t)
          -- ^Ty-value
    DFstSigmaWith : Ty (ls, a, rs) -> CoTerm ls rs ctx rec (SigmaTimes s a b)
                  -- ^ Ty-coterm

--    DSndSigmaN : CoTerm ls rs ctx (ctx <:: x) c2 (subst1 (Mu (C x (FstSigmaN (CoVar 0)))) x)
--              -> CoTerm ls rs ctx rec (SigmaTimes s a b)
