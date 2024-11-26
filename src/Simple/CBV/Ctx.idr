module Simple.CBV.Ctx
import Simple.CBV.Ty

public export
-- an existential type
data Ex : (f : k -> Type) -> Type where 
  E : {n : k} -> {f : k -> Type} -> f n -> Ex f 

public export 
Ctx : Type 
Ctx = List (Ex Ty)
