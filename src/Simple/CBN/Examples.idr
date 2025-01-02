import Simple.CBN.Term
import Simple.CBN.Ty
import Data.List.Elem 

swapWith : {a, b : Ty} -> Cmd [With a b] [With b a]
swapWith = 
  C 
    (MatR 
      (C (Var Here) (CoVal $ Snd $ CoVar Here)) 
      (C (Var Here) (CoVal $ Fst $ CoVar Here)))
    (CoVal $ CoVar Here) 

swapPar : {a, b : Ty} -> Cmd [Par a b] [Par b a]
swapPar = 
  C 
    (MatPar 
      (C (Var Here) (CoVal $ Para (CoVar $ There Here) (CoVar Here)))) 
    (CoVal $ CoVar Here) 

fst : {a, b : Ty} -> Cmd [With a b] [a]
fst = C (Var Here) (CoVal $ Fst $ CoVar Here)

snd : {a, b : Ty} -> Cmd [With a b] [b]
snd = C (Var Here) (CoVal $ Snd $ CoVar Here)