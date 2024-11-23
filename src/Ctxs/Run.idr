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

