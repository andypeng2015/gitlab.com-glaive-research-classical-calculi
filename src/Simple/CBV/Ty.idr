module Simple.CBV.Ty 

public export
data Ty : Type where 
  Imp : Ty -> Ty -> Ty 
  Ten : Ty -> Ty -> Ty 
  Sum : Ty -> Ty -> Ty 
  One : Ty 
  NAT : Ty
  LIST : Ty 
  
public export 
Ctx : Type 
Ctx = List Ty 
