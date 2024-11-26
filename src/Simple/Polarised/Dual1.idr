%hide Prelude.Ops.infixl.(*)
infixr 5 ~> 
infixr 5 *

public export
data Kind : Type where 
  Set : Kind 
  Op : Kind -> Kind 
--  (*) : Kind -> Kind -> Kind 

-- Version where CBN is derived from CBV 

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
  Neg : Dual k k' -> Ty k -> Ty k'

--   Neg : {auto prf : Not k k1} -> Ty (Op k) -> Ty k1

Ten : Ty Set -> Ty Set -> Ty Set 
Ten = Mult

--TenProd : Ty (Set * Set) -> Ty (Set * Set) -> Ty (Set * Set) 
--TenProd = Mult 

Sum : Ty Set -> Ty Set -> Ty Set 
Sum = Add

Par : Ty (Op Set) -> Ty (Op Set) -> Ty (Op Set) 
Par l r = Neg L (Ten (Neg R l) (Neg R r))

With : Ty (Op Set) -> Ty (Op Set) -> Ty (Op Set) 
With l r = Neg L (Sum (Neg R l) (Neg R r))


data Ctx : Type where
  Nil : Ctx
  (::) : {k : Kind} -> Ty k -> Ctx -> Ctx

mapOp : Ctx -> Ctx
mapOp [] = []
mapOp ((::) {k=Set} x y) = Neg L x :: mapOp y  
mapOp ((::) {k=(Op Set)} x y) = Neg R x :: mapOp y  
mapOp ((::) {k = (Op s)} x y) = ?wht :: mapOp y 

public export
(++) : Ctx -> Ctx -> Ctx 
(++) [] as = as 
(++) (x::xs) as = x :: (xs ++ as)

public export
data Elem : Ty k -> Ctx -> Type where 
  Here  : Elem x (x :: xs)
  There : Elem x ys -> Elem x (y::ys)

--data Var' : Kind -> Sco d -> Type where
--  NV : Var' p (CS s p)
--  SV : Var' p s -> Var' p (CS s q)  

mutual 
  public export
  data Cmd : Ctx -> Ctx -> Type where 
    C   : {a : Ty k} -> Term g a d -> CoTerm g a d -> Cmd g d
    Co : Cmd g d -> Cmd (mapOp d) (mapOp g) 
    Co' : Cmd g d -> Cmd d g 
  
  public export
  data Term : Ctx -> Ty k -> Ctx -> Type where
    Val  : Value g a d -> Term g a d
    Mu   : Cmd g (a::d) -> Term g a d
    CoT : (p : Dual k k') -> Term g ty d 
        -> Term d (Neg p ty) g

  public export
  data Value : Ctx -> Ty k -> Ctx -> Type where    
    Var  : Elem a g     -> Value g a d

    Pair : Value g a d  -> Value g b d -> Value g (Mult a b) d
    Inl : {x, y : Ty k} -> Value g x d -> Value g (Add x y) d
    Inr : {x, y : Ty k} -> Value g y d -> Value g (Add x y) d

    CoV : {a : Ty k} -> (p : Dual k k') -> Value g a d 
      -> Value d (Neg p a) g

  data CoTerm : Ctx -> Ty k -> Ctx -> Type where
    CoVar : Elem a d -> CoTerm g a d
    Empty : CoTerm g a d
    Mut   : Cmd (a::g) d  -> CoTerm g a d
    MatM  : {x, y : Ty k} -> Cmd (x::y::g) d -> CoTerm g (Mult x y) d
    MatA  : {x, y : Ty k} 
        -> Cmd (x::g) d -> Cmd (y::g) d -> CoTerm g (Add x y) d 
    CoC : (p : Dual k k') -> CoTerm g ty d 
        -> CoTerm d (Neg p a) g

--    CoC : 
-- | Derived Judgements
TermP : Ctx -> Ty Set -> Ctx -> Type
TermP = Term 

CoTermP : Ctx -> Ty Set -> Ctx -> Type 
CoTermP = CoTerm 

TermN : Ctx -> Ty (Op Set) -> Ctx -> Type 
TermN = CoTerm 

CoTermN : Ctx -> Ty (Op Set) -> Ctx -> Type 
CoTermN = Term  

ValueP : Ctx -> Ty Set -> Ctx -> Type 
ValueP = Value 

Stack : Ctx -> Ty (Op Set) -> Ctx -> Type 
Stack = Value

-- Commands
CPos : {a : Ty Set} -> TermP g a d -> CoTermP g a d -> Cmd g d
CPos = C 

CNeg : {a : Ty (Op Set)} -> CoTermN g a d -> TermN g a d -> Cmd g d
CNeg t c = Co' $ C (CoT R t) (CoC R c)

-- | Variables
VarP   : Elem a g    -> ValueP g a d
VarP = Var 

CoVarP : Elem a d    -> CoTermP g a d
CoVarP = CoVar 

VarN   : {a : Ty (Op Set)} -> Elem a d -> Value g (Neg R a) d
VarN v = let x = CoV L (VarP ?v''') in ?zz

CoVarN : Elem a g    -> TermN g a d
CoVarN v = ?xes (CoVar ?xa) 

-- Mu
MuPos : Cmd g (a::d) -> TermP g a d
MuPos = Mu 

-- probably wrong, I think `a` needs to be Ty (Op Set)
MuNeg : {a : Ty Set} -> Cmd (a::g) d -> Term g (Neg L a) d
MuNeg c = CoT L $ MuPos (Co' c)

--MuNeg' : {a : Ty (Op Set)} -> Cmd (a::g) d -> Term g a d
--MuNeg' c = CoT L $ MuPos ?xx

--  ?cots $ Mu (Co c)
--  CoT R $ Mu (Co c)

-- Mut
MutPos : Cmd (a::g) d -> CoTermP g a d
MutPos = Mut

MutNeg : Cmd g (a::d) -> TermN g a d
MutNeg c = ?cots' $ Mut (Co c) 

-- Additive connectives
InlPos : {x, y : Ty Set} -> ValueP g x d -> ValueP g (Sum x y) d
InlPos v = Inl v 

InrPos : {x, y : Ty Set} -> ValueP g y d -> ValueP g (Sum x y) d
InrPos v = Inr v 

Fst : {x, y : Ty (Op Set)} -> Stack g x d -> Stack g (With x y) d
Fst v = CoV L (InlPos (CoV R v)) 

Snd : {x, y : Ty (Op Set)} -> Stack g y d -> Stack g (With x y) d
Snd v = CoV L (InrPos (CoV R v)) 

MatSum : {x, y : Ty Set} -> Cmd (x::g) d -> Cmd (y::g) d 
      -> CoTermP g (Sum x y) d 
MatSum = MatA 

MatWith : {x, y : Ty (Op Set)} -> Cmd g (x::d) -> Cmd g (y::d) 
       -> TermN g (With x y) d
MatWith c1 c2 = CoC L (MatA (Co' c1) (Co' c2))

-- Multiplicative connectives
MatMPos  : {x, y : Ty Set} -> Cmd (x::y::g) d -> CoTermP g (Ten x y) d
MatMPos = MatM 

MatMNeg  : {x, y : Ty (Op Set)} -> Cmd g (x::y::d) -> TermN g (Par x y) d
MatMNeg c = CoC L $ MatM (Co' c)

MatMNeg'  : {x, y : Ty (Op Set)} -> Cmd g (x::y::d) -> TermN g (Par x y) d
MatMNeg' c = CoC L $ MatMPos ?xx''

PairPos : ValueP g a d -> ValueP g b d -> ValueP g (Ten a b) d
PairPos = Pair 

PairNeg : {a, b : Ty (Op Set)} -> Stack g a d 
       -> Stack g b d -> Stack g (Par a b) d
PairNeg l r = 
  CoV L $ Pair (CoV R l) (CoV R r)

-- CoV R ?b
-- Complex (co)terms
ValPos : ValueP g a d -> TermP g a d 
ValPos = Val 

ValNeg : Stack g a d -> CoTermN g a d 
ValNeg = Val

