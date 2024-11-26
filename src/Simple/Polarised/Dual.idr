%hide Prelude.Ops.infixl.(*)
infixr 5 ~> 
infixr 5 *

public export
data Kind : Type where 
  Set : Kind 
  Op : Kind -> Kind 
  (*) : Kind -> Kind -> Kind 

data Dual : Kind -> Kind -> Type where
  L : Dual Set (Op Set)
  R : Dual (Op Set) Set
  Step : Dual k1 k2 -> Dual (Op (Op k1)) k2

public export
data Ty : Kind -> Type where 
  Zero : Ty k
  Add : Ty k -> Ty k -> Ty k 
  One : Ty k
  Mult : Ty k -> Ty k -> Ty k 
  Neg : Ty k -> Ty (Op k)

--   Neg : {auto prf : Not k k1} -> Ty (Op k) -> Ty k1

-- Version where both kinds are primitive

Ten : Ty Set -> Ty Set -> Ty Set 
Ten = Mult

TenProd : Ty (Set * Set) -> Ty (Set * Set) -> Ty (Set * Set) 
TenProd = Mult 

Sum : Ty Set -> Ty Set -> Ty Set 
Sum = Add

Par : Ty (Op Set) -> Ty (Op Set) -> Ty (Op Set) 
Par = Mult

With : Ty (Op Set) -> Ty (Op Set) -> Ty (Op Set) 
With = Add

data Ctx : Type where
  Nil : Ctx
  (::) : Ty k -> Ctx -> Ctx

public export
(++) : Ctx -> Ctx -> Ctx 
(++) [] as = as 
(++) (x::xs) as = x :: (xs ++ as)

public export
data Elem : Ty k -> Ctx -> Type where 
  Here  : Elem x (x :: xs)
  There : Elem x ys -> Elem x (y::ys)

mutual 
  public export
  data Cmd : Ctx -> Ctx -> Type where 
    C   : {a : Ty k} -> Term g a d -> CoTerm g a d -> Cmd g d
    Co : Cmd g d -> Cmd d g 
    Prod : Cmd g d -> Cmd g d -> Cmd g d  

  public export
  data Term : Ctx -> Ty k -> Ctx -> Type where
    Val  : Value g a d -> Term g a d
    Mu   : Cmd g (a::d) -> Term g a d
--    Co   : CoTerm g a d -> Term d a g 

  public export
  data Value : Ctx -> Ty k -> Ctx -> Type where    
    Var  : Elem a g     -> Value g a d

    Pair : Value g a d  -> Value g b d -> Value g (Mult a b) d
    Inl : {x, y : Ty k} -> Value g x d -> Value g (Add x y) d
    Inr : {x, y : Ty k} -> Value g y d -> Value g (Add x y) d

    CoV : {a : Ty Set} -> Value g a d -> Value d (Neg a) d 

  data CoTerm : Ctx -> Ty k -> Ctx -> Type where
    CoVar : Elem a d -> CoTerm g a d
    Empty : CoTerm g a d
    Mut   : Cmd (a::g) d  -> CoTerm g a d
    MatM  : {x, y : Ty k} -> Cmd (x::y::g) d -> CoTerm g (Mult x y) d
    MatA  : {x, y : Ty k} 
        -> Cmd (x::g) d -> Cmd (y::g) d -> CoTerm g (Add x y) d 

-- | Derived Judgements
TermP : Ctx -> Ty Set -> Ctx -> Type
TermP = Term 

CoTermP : Ctx -> Ty Set -> Ctx -> Type 
CoTermP = CoTerm 

TermN : Ctx -> Ty (Op Set) -> Ctx -> Type 
TermN g t d = CoTerm d t g 

CoTermN : Ctx -> Ty (Op Set) -> Ctx -> Type 
CoTermN g t d = Term d t g 

ValueP : Ctx -> Ty Set -> Ctx -> Type 
ValueP = Value 

Stack : Ctx -> Ty (Op Set) -> Ctx -> Type 
Stack g t d = Value d t g 

-- Commands
CPos : {a : Ty Set} -> TermP g a d -> CoTermP g a d -> Cmd g d
CPos = C 

CNeg : {a : Ty (Op Set)} -> CoTermN g a d -> TermN g a d -> Cmd g d
CNeg t c = Co (C t c)

-- | Variables
VarP   : Elem a g    -> ValueP g a d
VarP = Var 

CoVarP : Elem a d    -> CoTermP g a d
CoVarP = CoVar 

VarN   : Elem a d    -> Stack g a d
VarN = Var 

CoVarN : Elem a g    -> TermN g a d
CoVarN = CoVar 

-- Mu
MuPos : Cmd g (a::d) -> TermP g a d
MuPos = Mu 

MuNeg : Cmd (a::g) d -> CoTermN g a d
MuNeg c = Mu (Co c)

-- Mut
MutPos : Cmd (a::g) d -> CoTermP g a d
MutPos = Mut

MutNeg : Cmd g (a::d) -> TermN g a d
MutNeg c = Mut (Co c) 

-- Additive connectives
InlPos : {x, y : Ty Set} -> Value g x d -> Value g (Sum x y) d
InlPos v = Inl v

Fst : {x, y : Ty (Op Set)} -> Stack g x d -> Stack g (With x y) d
Fst s = Inl s

MatSum : {x, y : Ty Set} -> Cmd (x::g) d -> Cmd (y::g) d 
      -> CoTermP g (Sum x y) d 
MatSum = MatA 

MatWith : {x, y : Ty (Op Set)} -> Cmd g (x::d) -> Cmd g (y::d) 
       -> TermN g (With x y) d
MatWith c1 c2 = MatA (Co c1) (Co c2)

-- Multiplicative connectives
MatMPos  : {x, y : Ty Set} -> Cmd (x::y::g) d -> CoTermP g (Ten x y) d
MatMPos = MatM 

MatMNeg  : {x, y : Ty (Op Set)} -> Cmd g (x::y::d) -> TermN g (Par x y) d
MatMNeg c = MatM (Co c)

PairPos : ValueP g a d -> ValueP g b d -> ValueP g (Ten a b) d
PairPos = Pair 

PairNeg : Stack g a d -> Stack g b d -> Stack g (Par a b) d
PairNeg = Pair 

-- Complex (co)terms
ValPos : ValueP g a d -> TermP g a d 
ValPos = Val 

ValNeg : Stack g a d -> CoTermN g a d 
ValNeg = Val

