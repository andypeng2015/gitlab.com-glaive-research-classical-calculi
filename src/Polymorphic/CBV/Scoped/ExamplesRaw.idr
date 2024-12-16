module Polymorphic.CBV.Scoped.ExamplesRaw

import Polymorphic.CBV.Scoped.Raw as Raw
import Polymorphic.CBV.Scoped.ToDeBruijn
import Polymorphic.CBV.Scoped.Ty
import Polymorphic.CBV.Scoped.Named 
import Polymorphic.CBV.Scoped.Term as Core
import Ctxs.KNat
import Ctxs.KFin

-- Examples
public export
BOOL : Ty
BOOL = One + One

public export
NAT : Ty 
NAT = Fix "x" (One + TVar "x")

public export 
LIST : Ty -> Ty 
LIST a = Fix "x" (One + (Ten a "x"))

public export
False : Value 
False = Inl Triv

public export
True : Value 
True = Inr Triv

public export
-- id : i : a |- o : a
id : Cmd 
id = C "x" "o" 

public export
-- x : (Bool, One) |- o : (One, Bool)
swap : Cmd
swap = C "x"
  (MatP "l" BOOL "r" One 
    (C (Val (Pair "r" "l")) "o"))

public export
-- i : Bool |- o : Bool
not : Cmd 
not = C "i" (MatS "l" One "r" One (C (Val True) "o") (C (Val False) "o"))

public export
-- i : (Bool, Triv) |- o : Bool
fst : Cmd 
fst = C "i" (MatP "l" BOOL "r" One (C "l" "o"))

public export
-- i : (Bool, Triv) |- o : Triv
snd : Cmd 
snd = C "i" (MatP "l" BOOL "r" One (C "r" "o"))

public export
natZ : Value  
natZ = In $ Inl Triv 

public export
natS : Value -> Value
natS v = In $ Inr v 

public export
nat3 : Value  
nat3 = natS $ natS $ natS natZ 

public export
-- (a, b) : Nat |- o : Nat
plus : Cmd 
plus = 
  C "ab" (MatP "a" NAT "b" NAT $  
    C "a" (Out "nat" NAT (C "nat" (
        (MatS "zero" One "succ" NAT 
          (C "b" "o") 
          (C "b" "o")))))) 

plus' : Cmd 
plus' = C "ab" (MatP "a" NAT "b" NAT $ C ?asx ?xls)

-- TODO: existential length
length : Cmd 
length = C "l" (Out "list" (LIST BOOL) 
  (C "list" (MatS "zero" One "cons" (LIST BOOL) 
    (C (Val natZ) "o") (C "cons" "o"))) )


fix : (Lazy a -> a) -> a
fix f = f (fix f) 

public export
pfix : (Lazy (gam, x) -> x) -> (gam -> x)
pfix f = \gam => fix (\x => f (gam, x))

public export
len : List Nat -> Nat 
len = fix go where 
  go : (Lazy (List Nat -> Nat)) -> List Nat -> Nat
  go f [] = 0
  go f (x :: xs) = 1 + f xs

public export
goLen : (List Nat, Nat) -> Nat
goLen ([], n) = n 
goLen ((x :: xs), n) = n + 1 


public export
fixes : ((gam, x) -> x) -> (gam -> x)
fixes f gam = f (gam, fixes f gam)


sumF : ((Nat, Nat), Nat) -> Nat
sumF ((n1, n2), m) = ?what 

sum : (Nat, Nat) -> Nat 
sum = pfix ?go

fact = fix (\rec, n => if n == 0 then 1 else n * rec (n-1)) 5


-- (rec : List Nat -> Nat) (list : List Nat) |- Nat

-- (rem : NAT), (l : LIST) |- o : NAT, rem : NAT

public export
nil : Value 
nil = In $ Inl Triv

public export
-- BOOL List
cons : Value -> Value -> Value 
cons a list = In $ Inr (Pair a list) 

public export
lengthF : Cmd 
lengthF = C "l" (Out "list" (LIST BOOL) (C "list" (MatS "zero" One "cons" (LIST BOOL)
  (C "rem" "o")
  (C (Val $ natS "rem") "rem"))))


-- List |- Nat
length'' : Cmd 
length'' = C (Val $ FixV "rem" NAT (
    C (Val $ Pair "rem" "list") (MatP "rem" NAT "list" (LIST BOOL) ?xl))) "o"

public export
length' : Cmd 
length' = C (Val $ FixV "rec" (LIST BOOL) 
  (C "rec" (Out "list" (LIST BOOL) 
    (C "list" (MatS "zero" One "cons" (LIST BOOL) 
    (C (Val natZ) "o") (C "cons" "rec")))))) "o" 


--C "l" (Out "list" (LIST BOOL) 
--  (C "list" 

-- https://learnyouahaskell.com/recursion
-- list reverse

--public export
--add : ((Nat, Nat) -> Nat) -> (Nat -> Nat)
--add f n = pfix f ?xx 

--add Zero b = b
--add (Succ a) b = Succ (add a b)
{-}
-- Bool + Triv -> Bool
caseL : Cmd 0 (S Z) 0 (S Z)
caseL = C 
  (Val $ Inl (Inr Triv)) (MatS BOOL One 
    (C (Val $ Var FZ) (CoVar FZ)) 
    (C (Val $ Var FZ) (CoVar FZ)))

-- (Bool x Triv) -> Triv
fst : Cmd 0 (S Z) 0 (S $ Z) 
fst = C 
  (Val $ Pair (Inl Triv) Triv) 
    (MatP BOOL One (C (Val $ Var (FS FZ)) $ (CoVar $ FZ)))

---- Injection into a strict sum
--posInL : {a, b : Ty Set} -> Cmd [a] [Sum a b]
--posInL = C (Val $ Inl $ VarP Here) (CoVarP Here)

---- Projection from a lazy product
--negFst :  {a, b : Ty Op} -> Cmd [With a b] [a]
--negFst = OpC (CoVal $ Fst $ VarN Here) (CoVarN Here) 

---- Intro for positive pair
--posPair : {a, b : Ty Set} -> Cmd [a, b] [Ten a b]
--posPair = C (Val $ Pair (VarP Here) (VarP $ There Here)) (CoVarP Here)
--
---- Elimination for a negative sum
--negPar : {a, b : Ty Op} -> Cmd [Par a b] [a, b]  
--negPar = OpC (CoVal $ Para (VarN Here) (VarN $ There Here)) (CoVarN Here) 

packObj : Cmd 0 (S Z) 0 (S Z)
packObj = C (Val $ Pack BOOL $ (Pair (Inl Triv) (Lam BOOL BOOL notb))) (CoVar FZ)

runObj : Cmd 0 (S Z) 0 (S Z) 
runObj = 
  C (Val $ Pack BOOL $ (Pair (Inr Triv) (Lam BOOL BOOL notb))) 
    (Unpack BoolObj (C (Val $ Var FZ) (MatP One (One + One ~> One + One) (C (Val $ Var $ FS FZ) (AppC (Inr Triv) (CoVar FZ))) )))

-- Cmd [] [Exists Set BoolObj] [BOOL]
unpackObj : Cmd 0 (S Z) 0 (S Z)
unpackObj = 
  C (Val $ Var FZ)  
    (Unpack BoolObj $
     C (Val $ Var FZ) 
       (MatP  BOOL BOOL 
        (C (Val $ Var $ FS FZ) 
          (AppC (Var FZ) (CoVar $ FZ)))))

-- merge : (a + b) |- a, b
caseL : Cmd 
caseL = C 
  (Val $ Inl False) 
    (MatS "b" BOOL "o" One 
      (C "b" "i") 
      (C "o" "i"))
