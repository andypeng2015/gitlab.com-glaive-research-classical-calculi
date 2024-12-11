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

-- (Bool x Triv) -> (Triv x Bool)
swap : Cmd 0 (S Z) 0 (S $ Z) 
swap = C (Val $ Pair (Inl Triv) Triv) 
  (MatP BOOL One (C (Val (Pair (Var $ FS FZ) (Var FZ))) (CoVar FZ)))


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


-- an object is `exists a . (a, a -> Bool)`
BoolObj : Ty 1 0
BoolObj = Ten (TVar FZ) (TVar FZ ~> BOOL)

BoolObjBool : Ty 0 0 
BoolObjBool = Ten BOOL (BOOL ~> BOOL)

--BoolObjNat : Ty 0 0 
--BoolObjNat = Ten NAT (NAT ~> BOOL)

-- not : (One + One) ~> (One + One)
notb : Cmd 0 (S (S Z)) 0 (S (S Z))
notb = C (Val $ Inr Triv) (MatS One One (C (Val $ Inr Triv) (CoVar FZ)) (C (Val $ Inl Triv) (CoVar FZ))) 

--packObj : Cmd [] [Ten BOOL (BOOL ~> BOOL)] [Exists Set BoolObj]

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
