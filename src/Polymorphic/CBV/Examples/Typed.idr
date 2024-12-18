import Polymorphic.CBV.Spec
import Polymorphic.Ty
import Polymorphic.Ctx
import Data.List.Elem 

BOOL : Ty g Set
BOOL = Sum One One

-- an object is `exists a . (a, a -> Bool)`
BoolObj : Ty [Set] Set
BoolObj = Ten (TVar Here) (TVar Here ~> BOOL)

notb : Value n g (Sum One One ~> Sum One One) d 

pack : {s : Kind} -> {a : Ty [] s} -> {f : Ty [s] k} ->  Cmd [] [subst1t f a] [Exists s f]
pack = C (Val $ Pack _ (Var Here)) (CoVar Here)  

-- Packs 'false' and 'not' into Obj. This is the correct one
packObj : Cmd [] [Ten BOOL (BOOL ~> BOOL)] [Exists Set BoolObj]
packObj = C (Val $ Pack BOOL $ (Pair (Inl Triv) notb)) (CoVar Here)

-- this is correct - all it can do is apply the function to its argument, 
-- without inspecting it
unpackObj' : Cmd [] [Exists Set BoolObj] [BOOL]
unpackObj' = 
  C (Val $ Var Here) 
    (Unpack $ 
      C (Val $ Var Here) 
        (MatP (C (Val $ Var $ There Here) (AppC (Var Here) (CoVar $ SK Here))))) 

--unpack : {s : Kind} -> {a : Ty [] s} -> {f : Ty [s] k} -> Cmd [] [Exists f] [subst1t f a] 
--unpack = C (Val $ Var Here) (Unpack $  C (Val $ Var Here) (CoVar Here))



subst1t : Cmd ks (x::g) d -> Value ks g x d -> Cmd ks g d

-- SystemF
--subTermTy1 : Term (k :: ks) (k ::: g) b -> (ty : Ty ks k) -> Term ks g (Clos b (Cons ty Id))

step : Cmd n g d -> Maybe (Cmd n g d)
-- new ones
step (C (Val (Pack a v)) (Unpack c)) = Just $ ?subx c a v 
--step (C (Val (PackF x)) (UnpackF y)) = Just $ subst1t y ?x''
step _ = Nothing 



{-
data Obj = forall a. (Show a) => Obj a

xs :: [Obj]
xs = [Obj 1, Obj "foo", Obj 'c']

doShow :: [Obj] -> String
doShow [] = ""
doShow ((Obj x):xs) = show x ++ doShow xs

-}