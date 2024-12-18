module Ctxs.Thin 
import Data.List.Elem 

%default total 

public export
Op : (List a -> List a -> Type) -> List a -> List a -> Type 
Op p l r = p r l 

public export
data Thin : List a -> List a -> Type where 
  Stop : Thin [][] 
  Drop : Thin g d -> Thin (a :: g) d
  Keep : Thin g d -> Thin (a :: g) (a :: d)

public export
renVar : Thin g g' -> Elem a g' -> Elem a g
renVar Stop v = v
renVar (Drop x) v = There $ renVar x v
renVar (Keep x) Here = Here
renVar (Keep x) (There y) = There $ renVar x y

public export
ids : {g : List a} -> Thin g g
ids {g = []} = Stop
ids {g = (x :: xs)} = Keep (ids {g=xs})

public export
DropT : {g : List a} -> Thin (v :: g) g
DropT = Drop ids

public export
comp : Thin d s -> Thin g d -> Thin g s 
comp x Stop = x
comp x (Drop y) = Drop (comp x y)
comp (Drop x) (Keep y) = Drop (comp x y)
comp (Keep x) (Keep y) = Keep (comp x y)

