module ExpSubst.Polymorphic.CBV.Pipeline.StructureCtx

import ExpSubst.Polymorphic.CBV.Raw
import ExpSubst.Polymorphic.CBV.Ctx
import ExpSubst.Polymorphic.CBV.Pipeline.Parser.Parser
import ExpSubst.Polymorphic.CBV.Pipeline.Parser.Ty

import Data.List

import Ctxs.Ctx1

%hide Data.List1.infixr.(:::)

-- This module exists to turn the result of parsing command signatures into a more structured form

public export
record StructSig where
  constructor Str
  ctxa : List Name
  ctxb : List Name
  ctxg : Ctx1 Name ctxa
  ctxd : Ctx1 Name ctxb
  cmd : Cmd

inferCtx : Ty -> List Name
inferCtx (TVar str) = [str]
inferCtx (TCoVar str) = [str]
inferCtx Zero = []
inferCtx One = []
inferCtx (x ~> y) = nub $ inferCtx x ++ inferCtx y
inferCtx (x + y) = nub $ inferCtx x ++ inferCtx y
inferCtx (Ten x y) = nub $ inferCtx x ++ inferCtx y
inferCtx (Fix str x) = delete str $ nub $ inferCtx x
inferCtx (Exists str x) = delete str $ nub $ inferCtx x

fromKinds : (ks : List a) -> (ctx ** Ctx1 a ctx)
fromKinds [] = ([] ** [])
fromKinds (x :: xs) = let (ctx ** ctx1) = fromKinds xs in
  (x :: ctx ** x ::: ctx1)

export infixr 9 +++
(+++) : (ctx' : List String) -> Ctx1 String ctx -> Ctx1 String (ctx' ++ ctx)
(+++) [] ctx1 = ctx1
(+++) (x :: xs) ctx1 = x ::: (xs +++ ctx1)

fromListX : List (Name, Ty) -> (ctx ** Ctx1 Name ctx)
fromListX [] = ([] ** [])
fromListX ((s, ty) :: xs) = let
  (ctx ** ctx1) = fromListX xs
  ctx' = inferCtx ty in
  (ctx' ++ ctx ** s :: ctx' +++ ctx1)

public export
toStruct : SigCmd -> StructSig
toStruct (s, ((lhs, rhs), cmd)) = let
  (ctxa ** ctxg) = fromListX lhs
  (ctxb ** ctxd) = fromListX rhs in
    Str ctxa ctxb ctxg ctxd cmd

public export
Show StructSig where
  showPrec d (Str ctxa ctxb ctxg ctxd cmd) = show ctxa ++ " " ++ show cmd

public export
toStructs : List SigCmd -> List StructSig
toStructs = map toStruct