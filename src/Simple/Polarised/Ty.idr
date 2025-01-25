module Simple.Polarised.Ty

export infixr 3 * 
export infixr 3 ~>

public export
data Kind : Type where 
  Set : Kind 
  Op : Kind 
  (*) : Kind -> Kind -> Kind 
  (~>) : Kind -> Kind -> Kind

public export
data Dual : Kind -> Kind -> Type where
  L : Dual Set Op
  R : Dual Op Set

public export
data Ty : Kind -> Type where 
  Zero : Ty k
  Add : Ty k -> Ty k -> Ty k 
  One : Ty k
  Mult : Ty k -> Ty k -> Ty k 
  Not : Dual c op -> Ty c -> Ty op 
  Shift : Dual c op -> Ty c -> Ty op 

public export
data Ctx : Type where
  Nil : Ctx
  (::) : {k : Kind} -> Ty k -> Ctx -> Ctx

public export
(++) : Ctx -> Ctx -> Ctx 
(++) [] as = as 
(++) (x::xs) as = x :: (xs ++ as)

public export
data Elem : (k : Kind) -> Ty k -> Ctx -> Type where 
  Here  : Elem k x (x :: xs)
  There : Elem k x ys -> Elem k x (y::ys)

public export
NotN : Ty Op -> Ty Set 
NotN = Not R

public export
NotP : Ty Set -> Ty Op 
NotP = Not L 

public export
Down : Ty Op -> Ty Set 
Down = Shift R 

public export
Up : Ty Set -> Ty Op 
Up = Shift L 

public export
Ten : Ty Set -> Ty Set -> Ty Set 
Ten = Mult  

public export
Sum : Ty Set -> Ty Set -> Ty Set 
Sum = Add  

public export
Par : Ty Op -> Ty Op -> Ty Op 
Par = Mult  

public export
With : Ty Op -> Ty Op -> Ty Op 
With = Add

public export
--a -> b == (¬a) par b
Imp : Ty Set -> Ty Op -> Ty Op 
Imp a b = Par (NotP a) b 

