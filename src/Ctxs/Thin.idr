module Ctxs.Thin 
import Data.List.Elem 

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
wk : {g : List a} -> Thin (v :: g) g
wk = Drop ids
