module Simple.CBV.Ctx
import Simple.CBV.Ty

public export 
data Ctx : Type where 
  Nil : Ctx 
  (::) : Ty n -> Ctx -> Ctx 

--public export
--(++) : Ctx -> Ctx -> Ctx 
--(++) [] as = as 
--(++) (x::xs) as = x :: (xs ++ as)

public export
data Elem : Ty n -> Ctx -> Type where 
  Here : Elem x (x :: xs)
  There : Elem x ys -> Elem x (y::ys)

public export
data Thin : Ctx -> Ctx -> Type where 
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
ids : {g : Ctx} -> Thin g g
ids {g = []} = Stop
ids {g = (x :: xs)} = Keep (ids {g=xs})

public export
DropT : {g : Ctx} -> Thin (v :: g) g
DropT = Drop ids

public export
comp : Thin d s -> Thin g d -> Thin g s 
comp x Stop = x
comp x (Drop y) = Drop (comp x y)
comp (Drop x) (Keep y) = Drop (comp x y)
comp (Keep x) (Keep y) = Keep (comp x y)
