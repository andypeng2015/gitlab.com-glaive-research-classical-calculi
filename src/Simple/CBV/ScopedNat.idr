import Data.Fin

-- Some attempts to make the two contexts independent

mutual
  public export
  data Cmd : Nat -> Nat -> Type where
    C : Term g d -> CoTerm g d -> Cmd g d

  public export
  data Term : Nat -> Nat -> Type where
    Val  : Value g d -> Term g d
    Mu   :  Cmd g (S d) -> Term g d

  public export
  data Value : Nat -> Nat -> Type where
    Var  : Fin g -> Value g d

  public export
  data CoTerm : Nat -> Nat -> Type where
    CoVar : Fin d -> CoTerm g d
    Mut   : Cmd (S g) d -> CoTerm g d

namespace Groan
  data BVec : Nat -> Nat -> Nat -> Type where
    Nil : BVec g Z Z
    Cons : Value g d' -> LTE d d' -> BVec g t d -> BVec g (S t) d'
--    IncLte : BVec g t {d, d'} lte -> BVec g t (LTESucc lte)

--    Cons : Value g d -> BVec g t {d, d'} lte -> BVec g (S t) {d, d'} lte
--    IncLte : BVec g t {d, d'} lte -> BVec g t (LTESucc lte)

  subVar : BVec g' g d' -> Fin g -> Value g' d'
  subVar (Cons x prf y) FZ = x
  subVar (Cons y LTEZero z) (FS x) = subVar ?fx x
  subVar (Cons y (LTESucc w) z) (FS x) = ?wj_6

namespace Corbyn
  data BVec : Nat -> Nat -> {d, d' : Nat} -> LTE d d' -> Type where
    Nil : BVec g Z LTEZero
    (::) : Value g d' -> BVec g t {d, d'} lte -> BVec g (S t) {d, d'} lte
--    IncLte : BVec g t {d, d'} lte -> BVec g t (LTESucc lte)

--    Cons : Value g d -> BVec g t {d, d'} lte -> BVec g (S t) {d, d'} lte
--    IncLte : BVec g t {d, d'} lte -> BVec g t (LTESucc lte)

  subVar : BVec g' g {d, d'} lte -> Fin g -> Value g' d'
  subVar (x :: y) FZ = x
  subVar (y :: z) (FS x) = subVar z x


  exEnv : BVec 1 1 LTEZero
  exEnv = [Var FZ]

  exEnv' : BVec 1 1 (LTESucc LTEZero)
  exEnv' = (?v1 :: ?xl)

--  subVar (IncLte x) FZ = ?wj_3
--  subVar (IncLte y) (FS x) = ?wj_5

--    Cons : Value g dl -> BVec g t d

    --LTESucc
--data BVec (A : Set) {n m : Nat} : n <= m -> Set where
--    [] : BVec A zero-lte
--    _::_ : {p : n <= m} -> A -> BVec A p -> BVec A (succ-lte p)
namespace Meh
  data Vect : Nat -> Nat -> Nat -> Type where
    Nil  : Vect g (S t) d
    (::) : Value g d -> Vect g t d -> Vect g (S t) d

  subVar : Vect g' g d' -> Fin g -> Value g' d'
  subVar [] FZ = ?Wx_2
  subVar (x :: y) FZ = ?Wx_3
  subVar [] (FS x) = ?Wx_4
  subVar (y :: z) (FS x) = ?Wx_5

namespace Support
  data Vect : Nat -> Nat -> Nat -> Type where
    Nil  : Vect Z Z Z
    SuppL : Vect g t d -> Vect (S g) t d
    SuppR : Vect g t d -> Vect g t (S d)
    (::) : Value g d -> Vect g g' d -> Vect g (S g') d

  subVar : Vect g' g d' -> Fin g -> Value g' d'
  subVar (SuppL x) FZ = ?subVar_rhs_2
  subVar (SuppR x) FZ = ?subVar_rhs_3
  subVar (x :: y) FZ = x
  subVar (SuppL x) (FS y) = ?subVar_rhs_5
  subVar (SuppR x) (FS y) = ?subVar_rhs_6
  subVar (x :: z) (FS y) = subVar z y


namespace FinList
  data Vect : (p : Nat -> Nat -> Type) -> Nat -> Nat -> Nat -> Type where
    Nil  : Vect p g (S t) d
    (::) : p g d -> Vect p g t d -> Vect p g (S t) d

--  ex : FinList 3 Nat
--  ex = FLS 4 $ FLS 5 FLZ

  subVar' : Vect Value g' g d' -> Fin g -> Value g' d'
  subVar' [] FZ = ?wx_3
  subVar' (x :: y) FZ = ?wx_4
  subVar' [] (FS x) = ?wx_5
  subVar' (y :: z) (FS x) = ?wx_6

namespace BVect
  public export
  data Vect : (p : Nat -> Nat -> Type) -> Nat -> Nat -> Nat -> Type where
    Nil  : Vect p g Z d
    (::) : p g d -> Vect p g g' d -> Vect p g (S g') d

  data BVec : (p : Nat -> Nat -> Type) -> Nat -> Nat -> Nat -> Type where
    Vec : Vect p g g' d -> BVec p g g' d
    ExtR : BVec p g g' d -> BVec p g g' (S d)

  Env : Nat -> Nat -> Nat -> Type
  Env = BVec Value

  CoEnv : Nat -> Nat -> Nat -> Type
  CoEnv = BVec CoTerm

  keepC : CoEnv g d d' -> CoEnv g (S d) (S d')
  keepS : Env g g' d   -> Env (S g) (S g') d

  subVar : BVec Value g' g d' -> Fin g -> Value g' d'
  subVar (Vec (x :: y)) FZ = x
  subVar (ExtR x) FZ = subVar ?xs FZ
  --subVar (ExtL x) FZ = ?subVar_rhs_4
  subVar (Vec (x :: z)) (FS y) = subVar (Vec z) y
  subVar (ExtR x) (FS y) = ?Xxx --subVar x ?ys's

  --subVar (ExtL x) (FS y) = subVar ?x'' y
  --subVar (ConsV x y) Here = x
  --subVar (ConsV y z) (There x) = subVar z x


  mutual
    subst : Env g' g d' -> CoEnv g' d d' -> Cmd g d -> Cmd g' d'
    subst env stk (C x y) = ?wx_0

    substTerm : Env g' g d' -> CoEnv g' d d' -> Term g d -> Term g' d'
    substTerm env stk (Val x) = ?wsx_0
    substTerm env stk (Mu x) =
      Mu $ subst (ExtR env) (keepC stk) x

    substValue : Env g' g d' -> CoEnv g' d d' -> Value g d -> Value g' d'
    substValue env stk (Var x) = subVar env x

    substCoTerm : Env g' g d' -> CoEnv g' d d' -> CoTerm g d -> CoTerm g' d'
    substCoTerm env stk (CoVar x) = ?wxsss_0
    substCoTerm env stk (Mut x) =
      Mut $ subst (keepS env) (?ExtLs stk) x
