module Simple.CBV.Raw 

import Simple.CBV.Ty 

public export
Name : Type 
Name = String 

-- Surface Syntax 
mutual
  public export
  data Cmd : Type where 
    C : Term -> CoTerm -> Cmd
    Let : (Name, Ty n) -> Cmd -> Cmd -> Cmd

  public export
  data Term : Type where
    Val  : Value -> Term
    Mu   : (n : Nat) -> (Name, Ty n) -> Cmd -> Term

  public export
  data Value : Type where
    Var  : (n : Nat) -> (Name, Ty n) -> Value
    Pair : Value -> Value -> Value
    Inl : Ty n -> Value -> Value
    Inr : Ty n -> Value -> Value
    Lam  : (a, b : (Name, Ty n)) -> Cmd -> Value
    FixV : (Name, Ty n) -> Cmd -> Value
    Triv : Value 
    In   : (n : Nat) -> (t : Ty (S n)) -> Value  -> Value

  public export
  data CoTerm : Type where
    CoVar : (n : Nat) -> (Name, Ty n) -> CoTerm
    Empty : (n : Nat) -> Ty n -> CoTerm
    Mut   : (Name, Ty n) -> Cmd -> CoTerm
    MatP  : (n : Nat) -> (x, y : (Name, Ty n)) -> Cmd -> CoTerm
    MatS  : (n : Nat) -> (x, y : (Name, Ty n)) -> Cmd -> Cmd -> CoTerm 
    AppC  : Value -> CoTerm -> CoTerm
    Out   : (t : Ty (S n)) -> Cmd -> CoTerm            

-- Examples:

--Fix : {a : Ty n} -> Cmd (a::g) (a::d) -> Cmd g (a::d) 
Fix : Cmd -> Cmd 
Fix c = C (Val $ FixV ("c", ?a) c) (CoVar 0 ("out", ?b))

{-
Prelude> let fact n = if n == 0 then 1 else n * fact (n-1) in fact 5
120
Prelude> fix (\rec n -> if n == 0 then 1 else n * rec (n-1)) 5
120

fix (\rec f l -> if null l then [] else f (head l) : rec f (tail l)) (+1) [1..3]
[2,3,4]
-}
--natElim :  {a : Ty n} -> Cmd [] [a] -> Cmd [Ten a NAT] [a] -> Cmd [NAT] [a]
--natElim : Cmd -> Cmd -> Cmd 
--natElim acc plus = 
--  Fix  
--    (C (Mu ("y", ?v) ?natCaseTrue)
--       (MatS ("v1", ?vs) ("v2", ?vs2) acc ?c2))

--natElim acc plus = let t = in  
-- Fix
--    (C 
--      (shiftTerm (Mu natCaseTrue)) 
--      (MatS
--        (shiftCmd acc)
--        (shiftCmd $ Let {g=[a, NAT]} {d=[a]} {b=(Ten a NAT)} 
--          (shiftCmd $ 
--            (C {g=[a, NAT]} {d=[Ten a NAT]} (Val $ Pair (Var $ Here) (Var $ There Here)) (CoVar Here)))
--          (shiftCmd plus))))
