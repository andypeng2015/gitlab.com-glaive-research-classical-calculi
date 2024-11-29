module IsoRecursive.CBV.Ctx
import IsoRecursive.CBV.Ty
import Data.List.Elem 
import Control.Function 
import Decidable.Equality

public export
-- an existential type
data Ex : (f : k -> Type) -> Type where 
  E : {n : k} -> {f : k -> Type} -> f n -> Ex f 

public export 
Ctx : Type 
Ctx = List (Ex Ty)

public export
Scope : Type 
Scope = Pair String (Ex Ty)

public export
NamedCtx : Type 
NamedCtx = List Scope 

public export
forgetNames : NamedCtx -> Ctx 
forgetNames [] = []
forgetNames (sc :: xs) = snd sc :: forgetNames xs

public export
forgetElem : Elem s ctx -> Elem (snd s) (forgetNames ctx) 
forgetElem Here = Here
forgetElem (There z) = There $ forgetElem z

public export
{n : Nat} -> Injective (E {n, f=Ty}) where
  injective Refl = Refl

public export
inj : {n1, n2 : Nat} -> Not (n1 = n2) -> Not (Ty n1 = Ty n2)
inj f Refl = f Refl

public export
inj2 : {x : Ty n1} -> {y : Ty n2} 
    -> Not (x = y) -> Not (E {n=n1, f=Ty} x = E {n=n2} y)
inj2 f Refl = f Refl

public export
injx : {n1, n2 : Nat} ->  {x : Ty n1} -> {y : Ty n2} -> Not (n1 = n2) 
  -> Not (E {n=n1, f=Ty} x = E {n=n2, f=Ty} y)
injx fs Refl = fs Refl 

public export
DecEq (Ex Ty) where
  decEq (E {n=n1} x) (E {n=n2} y) with (decEq n1 n2)
    decEq (E {n=n1} x) (E {n=n1} y) | (Yes Refl) with (decEq x y)
      decEq (E {n=n1} y) (E {n=n1} x) | (Yes Refl) | prf = decEqCong prf 
    decEq (E {n=n1} x) (E {n=n2} y) | No con  = No $ injx con