module Ctxs.ThinOp 
import Data.List.Elem 

public export
data ThinOp : List a -> List a -> Type where 
  Stop : ThinOp [][] 
  Add : ThinOp g d -> ThinOp g (a::d)
  Keep : ThinOp g d -> ThinOp (a :: g) (a :: d)

public export
ids : {g : List a} -> ThinOp g g
ids {g = []} = Stop
ids {g = (x :: xs)} = Keep (ids {g=xs})

public export
addT : {g : List a} -> ThinOp g (v::g)
addT = Add ids

public export
addL : {g : List a} -> ThinOp [] g 
addL {g = []} = Stop
addL {g = (x :: xs)} = Add $ addL
{-}
public export
renVar : ThinOp g g' -> Elem a g' -> Elem a g
renVar Stop v = v
renVar (Drop x) v = There $ renVar x v
renVar (Keep x) Here = Here
renVar (Keep x) (There y) = There $ renVar x y


public export
DropT : {g : List a} -> ThinOp (v :: g) g
DropT = Drop ids

public export
comp : ThinOp d s -> ThinOp g d -> ThinOp g s 
comp x Stop = x
comp x (Drop y) = Drop (comp x y)
comp (Drop x) (Keep y) = Drop (comp x y)
comp (Keep x) (Keep y) = Keep (comp x y)
