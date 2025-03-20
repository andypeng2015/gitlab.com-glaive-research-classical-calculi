import ExpSubst.Polymorphic.Polar.Term
import ExpSubst.Polymorphic.Polar.Ty
import Ctxs.Ctx1
import Data.List.Elem 
{-
BOOL : Ty g k d
BOOL = One + One

id : Cmd (Set :: Nil) (Set :: Nil)
id = C (Val $ VarP Here) (CoVarP Here)

BoolObj : Ty [Set] Set []
BoolObj = Ten (TVar Here) (TVar Here ~> BOOL)

notb : Cmd [Op, Set] [Set, Set]
--notb = COp (Val $ VarP $ There Here) ?x00

packObj : Cmd (Set :: Nil) (Set :: Nil)
packObj = C (Val $ Pack BOOL $ (Pair (Inl Triv) (LamP BOOL BOOL notb))) (CoVarP Here)

runObj : Cmd (Set :: Nil) (Set :: Nil)
runObj = 
  C (Val $ Pack BOOL $ (Pair (Inr Triv) (LamP BOOL BOOL notb))) 
    (Unpack BoolObj (C (Val $ VarP Here) (MatP One (One + One ~> One + One) 
      (C (Val $ VarP $ There Here) (AppP (Inr Triv) (CoVarP Here))) )))

