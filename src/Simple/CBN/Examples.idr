import Simple.CBN.Term

import Data.List.Elem 

swapWith : Cmd [With a b] [With b a]
swapWith = 
  C 
    (MatR 
      (C (Var Here) (CoVal $ Snd $ CoVar Here)) 
      (C (Var Here) (CoVal $ Fst $ CoVar Here)))
    (CoVal $ CoVar Here) 

swapPar : Cmd [Par a b] [Par b a]
swapPar = 
  C 
    (MatPar 
      (C (Var Here) (CoVal $ Para (CoVar $ There Here) (CoVar Here)))) 
    (CoVal $ CoVar Here) 

fst : Cmd [With a b] [a]
fst = C (Var Here) (CoVal $ Fst $ CoVar Here)

snd : Cmd [With a b] [b]
snd = C (Var Here) (CoVal $ Snd $ CoVar Here)