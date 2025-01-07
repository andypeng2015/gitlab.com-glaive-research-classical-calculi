
import Ctxs.Thin 
import Data.List.Quantifiers
import Data.List.Elem
import Ctxs.Relevant 

data Map : a -> b -> List (a, b) -> Type where 
  Here  : Map a b ((a, b) :: ls)
  There : Map a b ls -> Map a b (x::ls)

data IsSubList : List a -> List a -> Type where
  Stop    :                      IsSubList         []    l
  Id    :                        IsSubList         l     l
  ConsR : IsSubList     l  m  -> IsSubList         l  (a::m)

ex : IsSubList g (a :: g)
ex = ConsR Id

data Ty : Type where 
  Imp : Ty -> Ty -> Ty 
  NTen : List (String, Ty) -> Ty 
  NSum : List (String, Ty) -> Ty 

One : Ty 
One = NSum [] 

Ctx : Type 
Ctx = List (String, Ty)

Swap : (ctx -> ty -> ctx -> Type) -> ctx -> ctx -> ty -> Type 
Swap p g d a = p g a d

data Scope : Type -> String -> Type where  
  InScope : (s : String) -> a -> Scope a s  

mutual
  data Cmd : List (String, Ty) -> List (String, Ty) -> Type where 
    C : {auto sd : IsSubList dl d} ->  {auto sg : IsSubList gr g} 
      -> Term g a dl -> CoTerm gr a d -> Cmd g d

  data Term : List (String, Ty) -> Ty -> List (String, Ty) -> Type where
    Val  : Value g a d  -> Term g a d
    Mu   : (s : String) -> Cmd g ((s, a)::d) -> Term g a d

  data Value : List (String, Ty) -> Ty -> List (String, Ty) ->  Type where    
    Var  : (s : String) -> {auto m : Map s ty g} -> Value g ty d 

--    Pairs : All (Swap Value g d) as -> Value g (NTen as) d

    Ins: Map s ty tys -> Value g ty d -> Value g (NSum tys) d

    Lam  : (a, b : String) -> Cmd ((a, tya)::g) ((b, tyb)::d) -> Value g (Imp tya tyb) d
    FixV : (a, b : String) -> Cmd ((a, tya)::g) ((a, tyb)::d) -> Value g tya d
    Init : Value g One d 

  data CoTerm : List (String, Ty) -> Ty -> List (String, Ty) ->  Type where
    CoVar : (s : String) -> {auto m : Map s ty d} -> CoTerm g ty d
    Empty : CoTerm g a d
    Mut   : (s : String) -> Cmd ((s, a)::g) d -> CoTerm g a d

--    MatchNPair : Cover tys g tysg -> Cmd tysg d -> CoTerm g (NTen tys) d 
    MatchNPair : Cover tys g tysg -> Cmd tysg d -> CoTerm g (NTen tys) d 
    MatchCase  : All (\ty => Cmd (ty::g) d) tys -> CoTerm g (NSum tys) d

--    MatchNPair'  : (x, y : String) -> Cmd ((x, xty)::(y, yty)::g) d -> CoTerm g (Ten xty yty) d
--    MatS  : (x, y : String) -> Cmd ((x, xty)::g) d -> Cmd ((y, yty)::g) d -> CoTerm g (Sum xty yty) d 

    AppC  : Value g a d -> CoTerm g b d -> CoTerm g (Imp a b) d

outl : CoTerm g (NSum [(a, aty), (b, bty)]) d -> CoTerm g aty d
outl e = Mut "x" $ C {dl=d} (Val $ Ins Here $ Var "x") e
-- TODO: Cmd version of `outl` 

--outl' : CoTerm g (NSum [(a, aty), (b, bty)]) d -> CoTerm g aty d

MatS  : Cmd (x::g) d -> Cmd (y::g) d -> CoTerm g (NSum [x, y]) d 
MatS left right = MatchCase [left, right]

fst : Cmd (("t", NTen [(a, aty), (b, bty)])::g) (("o", aty) :: d) 
fst = 
  C                   {dl=d, sg=Id} 
    (Val $ Var "t"    {m=Here}) 
    (MatchNPair ?cov $ 
      C               {dl=d, sg=Stop} 
      (Val $ Var "l"  {m=Here}) 
      (CoVar  "o" {m=Here}))

{-
renVar : (s' : String) -> Thin g' g -> Map s a g -> Map s' a g'
renVar s x y = ?renVar_rhs

mutual
  rename : Thin g' g -> Op Thin d d' -> Cmd g d -> Cmd g' d' 
  rename tl tr (C x y) = ?rename_rhs_0

  renameTerm : Thin g' g -> Op Thin d d' -> Term g a d -> Term g' a d' 
  renameTerm tl tr (Val x) = ?rename_rhsx_0
  renameTerm tl tr (Mu s x) = Mu s $ rename tl (Keep tr) x 

  renameValue : Thin g' g -> Op Thin d d' -> Value g a d -> Value g' a d' 
  renameValue tl tr (Var {m} s) = Var {m = renVar s tl m} s 
  renameValue tl tr (Pairs y) = ?what_1 
  renameValue tl tr (Ins e x) = ?what_2 
  renameValue tl tr (Lam str b x) = ?what_4 
  renameValue tl tr (FixV str b x) = ?what_5 
  renameValue tl tr Init = ?what_6 

public export
data Env : Ctx -> Ctx -> Ctx -> Type where 
  NilV  : Env g [] d 
  ConsV : (s : String) -> Value g a d -> Env g g' d -> Env g ((s, a)::g') d 

public export
data CoEnv : Ctx -> Ctx -> Ctx -> Type where 
  NilC  : CoEnv g Nil d 
  ConsC : (s : String) -> CoTerm g a d -> CoEnv g d' d -> CoEnv g ((s, a) :: d') d 

data BiEnv : Ctx -> Ctx -> Ctx -> Ctx -> Type where 
  S : {dl : Ctx} -> {auto subg : IsSubList gr g'} -> {auto subd : IsSubList dl d'} 
    -> Env g' g dl -> CoEnv gr d d' -> BiEnv g' g d d' 

extr : BiEnv g' g d d' -> BiEnv g' g (a::d) (a::d')

mutual 
  subst : BiEnv g' g d d' -> Cmd g d -> Cmd g' d' 
  subst b (C x y) = ?one_0 

  substTerm  : BiEnv g' g d d' -> Term g a d  -> Term g' a d' 
  substTerm b (Val x) = ?two_0 
  substTerm b (Mu s x) =  Mu s $ subst (extr b) x 

  substValue : BiEnv g' g d d' -> Value g a d -> Value g' a d' 
  substValue b (Var s) = ?three_0 
  substValue b (Pair x y) = ?three_1 
  substValue b (Inl x) = ?three_2 
  substValue b (Inr x) = ?three_3 
  substValue b (Lam str b1 x) = ?three_4 
  substValue b (FixV str b1 x) = ?three_5 
  substValue b Init = ?three_6 

  substCoTerm : BiEnv g' g d d' -> CoTerm g a d ->  CoTerm g' a d' 
  substCoTerm b c = ?for 

--merge : {a : Ty} -> Cmd [a] [c] -> Cmd [b] [c] -> Cmd [Sum a b] [c]
--merge l r = C (Val $ Var Here) (MatS l r)
--
--
----(List Nat, Nat) -> Nat
--lenF : Cmd [NAT, LIST] [NAT]
--
--len : Cmd [LIST] [NAT]
--len = let v = FixV lenF in C (Val $ v) (CoVar Here)
