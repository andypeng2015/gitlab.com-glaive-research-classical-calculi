module Ctxs.Run 

public export
data Run : Type -> Type where 
  Ok    : a -> Run a 
  Stuck : a -> Run a 
  Stop  : Run a  

public export
iter : (a -> Run a) -> a -> a
iter step = loop
  where
  loop : a -> a
  loop t = case step t of
    Stop => t
    Stuck a => a 
    Ok t2 => assert_total $ loop t2

public export
iter2 : (a -> Either a b) -> a -> b
iter2 f x = case f x of 
  (Left a) => iter2 f a 
  (Right b) => b

-- example of a function computed with iteration
addStep : (Nat, Nat) -> Either (Nat, Nat) Nat 
addStep (0, y) = Right y
addStep ((S k), y) = Left (k, S y)
