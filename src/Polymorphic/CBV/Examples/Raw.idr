module Polymorphic.CBV.Examples.Raw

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
id : Cmd 
id = C "x" "o" 
 
public export
swap : Cmd
swap = C "x"
  (MatP "l" BOOL "r" One 
      (C (Val (Pair "r" "l")) "o"))


swapSum : Cmd 
swapSum = C "sum" (MatS "l" BOOL "r" One 
  (C (Val $ Inr "l") "o") (C (Val $ Inl "r") "o"))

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
nil : Value 
nil = In $ Inl Triv

public export
-- BOOL List
cons : Value -> Value -> Value 
cons a list = In $ Inr (Pair a list) 

{-}
-- Bool + Triv -> Bool
caseL : Cmd 0 (S Z) 0 (S Z)
caseL = C 
  (Val $ Inl (Inr Triv)) (MatS BOOL One 
    (C (Val $ Var FZ) (CoVar FZ)) 
    (C (Val $ Var FZ) (CoVar FZ)))


{-
  Let : {a : Ty} -> Value g a d -> Cmd (a::g) d -> Cmd g d
  LetRec : {a : Ty} -> Value (a::g) a d -> Cmd (a::g) d -> Cmd g d
  FixV : Value (a::g) a d -> Value g a d

rec len.
 λ l. case l of inl xl ⇒ inl () | inr xr ⇒ inr (len (snd xr ))
-}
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
