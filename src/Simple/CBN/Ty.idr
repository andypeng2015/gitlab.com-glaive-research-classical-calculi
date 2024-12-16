module Simple.CBN.Ty

export infixr 5 ~>

public export
data Ty = 
    NAT 
  | With Ty Ty 
  | Par Ty Ty 
  | True 
  | False 
  | (~>) Ty Ty 
  | Bot 
  | Sub Ty Ty
  | Stream Ty 

public export 
Ctx : Type 
Ctx = List Ty 

