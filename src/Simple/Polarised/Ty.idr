data Kind : Type where 
  Pos : Kind 
  Neg : Kind 

data Ty : Kind -> Type where 
  Zero : Ty k
  Add : Ty k -> Ty k -> Ty k 
  One : Ty k
  Mult : Ty k -> Ty k -> Ty k 

With : Ty Neg -> Ty Neg -> Ty Neg 
With a b = Add a b 

Par : Ty Neg -> Ty Neg -> Ty Neg 
Par a b = Mult a b 

Top : Ty Neg
Top = One 

Void : Ty Pos
Void = Zero

public export
Sum : Ty Pos -> Ty Pos -> Ty Pos 
Sum a b = Add a b 
