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

public export
data Run2 : Type -> Type -> Type where 
  Err    : a -> Run2 a b 
  Ok2    : b -> Run2 a b 
  Stop2  : Run2 a b  

public export
iter3 : (b -> Run2 a b) -> b -> Either a b 
iter3 f x = case f x of 
  Err a => Left a
  Stop2 => Right x
  Ok2 a => iter3 f a


-- example of a function computed with iteration
addStep : (Nat, Nat) -> Either (Nat, Nat) Nat 
addStep (0, y) = Right y
addStep ((S k), y) = Left (k, S y)
