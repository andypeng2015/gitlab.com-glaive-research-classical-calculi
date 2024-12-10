import Polymorphic.CBV.Scoped.Term 
import Polymorphic.CBV.Scoped.Ty 
import Ctxs.KNat
import Ctxs.KFin

import Data.Fin 


--id : {a : Ty Set} -> Cmd [a] [a]
id : Cmd 0 (S Z) 0 (S Z)
id = C (Val $ Var FZ) (CoVar FZ)

idTriv : Cmd 0 (S Z) 0 (S Z)
idTriv = C (Val Triv) (Mut One $ C (Val $ Var FZ) (CoVar FZ)) 

BOOL : Ty g n
BOOL = One + One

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

-- Swap elements of a Pair
--test1' : {g, d : List Ty} -> Cmd [] [Ten Nat Nat] 
--test1' = stepIter 
--  (C (Val $ Pair Zero (Succ Zero)) 
--    (MatP (C (Val $ Pair (Var $ There $ Here) (Var Here)) (CoVar Here)))) 

-- Project a Nat from a pair


---- Positive identity 
--
--
---- Injection into a strict sum
--posInL : {a, b : Ty Set} -> Cmd [a] [Sum a b]
--posInL = C (Val $ Inl $ VarP Here) (CoVarP Here)
--
---- Projection from a lazy product
--negFst :  {a, b : Ty Op} -> Cmd [With a b] [a]
--negFst = OpC (CoVal $ Fst $ VarN Here) (CoVarN Here) 
--
---- Intro for positive pair
--posPair : {a, b : Ty Set} -> Cmd [a, b] [Ten a b]
--posPair = C (Val $ Pair (VarP Here) (VarP $ There Here)) (CoVarP Here)
--
---- Elimination for a negative sum
--negPar : {a, b : Ty Op} -> Cmd [Par a b] [a, b]  
--negPar = OpC (CoVal $ Para (VarN Here) (VarN $ There Here)) (CoVarN Here) 


-- an object is `exists a . (a, a -> Bool)`
BoolObj : Ty 1 0
BoolObj = Ten (TVar FZ) (TVar FZ ~> BOOL)

-- (One + One) ~> (One + One)
notb : Value n g b d

--packObj : Cmd [] [Ten BOOL (BOOL ~> BOOL)] [Exists Set BoolObj]

packObj : Cmd 0 (S Z) 0 (S Z)
packObj = C (Val $ Pack BOOL $ (Pair (Inl Triv) notb)) (CoVar FZ)

-- Cmd [] [Exists Set BoolObj] [BOOL]
unpackObj' : Cmd 0 (S Z) 0 (S Z)
unpackObj' = 
  C (Val $ Var FZ)  
    (Unpack BoolObj $  
     C (Val $ Var FZ) 
       (MatP  ?ys ?zs 
        (C (Val $ Var $ FS FZ) 
          (AppC (Var FZ) (CoVar $ FZ)))))
