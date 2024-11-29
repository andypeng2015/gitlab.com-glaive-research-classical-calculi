module IsoRecursive.CBV.Raw 

import IsoRecursive.CBV.Ty 
import IsoRecursive.CBV.Term 
import IsoRecursive.CBV.Ctx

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
    Mu   : Name -> Cmd -> Term

  public export
  data Value : Type where
    Var  : Name -> Value
    Pair : Value -> Value -> Value
    Inl : Value -> Value
    Inr : Value -> Value
    Lam  : (a, b : (Name, Ty n)) -> Cmd -> Value
    FixV : (Name, Ty n) -> Cmd -> Value
    Triv : Value 
    In   : Value  -> Value

  public export
  data CoTerm : Type where
    CoVar : Name -> CoTerm
    Empty : CoTerm
    Mut   : (String, Ex Ty) -> Cmd -> CoTerm
    MatP  : (n : Nat) -> (x, y : (Name, Ty n)) -> Cmd -> CoTerm
    MatS  : (n : Nat) -> (x, y : (Name, Ty n)) -> Cmd -> Cmd -> CoTerm 
    AppC  : Value -> CoTerm -> CoTerm
    Out   : (t : Ty (S n)) -> Cmd -> CoTerm            

public export
FromString Value where 
  fromString s = Var s 

public export
FromString Term where 
  fromString s = Val $ Var s 

public export
FromString CoTerm where 
  fromString s = CoVar s 

mutual
  public export
  forget : Cmd g t -> Raw.Cmd  
  forget (C x y) = C (forgetTerm x) (forgetCoTerm y)
  forget (Let {a} s x y) = Let (s, a) (forget x) (forget y)

  public export
  forgetTerm : Term g a d -> Raw.Term 
  forgetTerm (Val x) = Val $ forgetValue x
  forgetTerm (Mu s {n, a} x) = Mu s $ forget x 

  public export
  forgetValue : Value g a d -> Raw.Value 
  forgetValue (Var {n, a} s x) = Var s  
  forgetValue (Pair x y) = Pair (forgetValue x) (forgetValue y)
  forgetValue (Inl {x, y} a) = Inl $ forgetValue a
  forgetValue (Inr {x, y} a) = Inr $ forgetValue a
  forgetValue (Lam s t {a, b} x) = Lam (s, a) (t, b) $ forget x  
  forgetValue (FixV {a} s x) = FixV (s, a) $ forget x 
  forgetValue (In {n, f} x) = In $ forgetValue x
  forgetValue Triv = Triv

  public export
  forgetCoTerm : CoTerm g a d -> Raw.CoTerm 
  forgetCoTerm (CoVar s x) = CoVar s 
  forgetCoTerm (Empty {n, a}) = Empty 
  forgetCoTerm (Mut s {a} x) = Mut (s, E a) $ forget x  
  forgetCoTerm (MatP {n, x,y} a b c) = MatP n (a, x) (b, y) $ forget c 
  forgetCoTerm (MatS {n, x,y} a b c1 c2) = MatS n (a, x) (b, y) (forget c1) (forget c2)
  forgetCoTerm (AppC x y) = AppC (forgetValue x) (forgetCoTerm y) 
  forgetCoTerm (Out {f} x) = Out f $ forget x 


-- Examples:

--Fix : {a : Ty n} -> Cmd (a::g) (a::d) -> Cmd g (a::d) 
Fix : Cmd -> Cmd 
Fix c = C (Val $ FixV ("c", ?a) c) (CoVar "out")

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
