module ExpSubst.Polymorphic.Polar.Pipeline.StructureCtx

import ExpSubst.Polymorphic.Polar.Raw
import ExpSubst.Polymorphic.Polar.Pipeline.Parser.Parser
import ExpSubst.Polymorphic.Polar.Pipeline.Parser.Ty
import ExpSubst.Polymorphic.Polar.Ty
import ExpSubst.Polymorphic.Polar.Kind

import Data.List

import Ctxs.Ctx1

%hide Data.List1.infixr.(:::)

-- This module exists to turn the result of parsing command signatures into a more structured form

public export
record StructSig where
  constructor Str
  ctxa : Ctx
  ctxb : Ctx
  ctxg : Ctx1 (Name, Kind) ctxa
  ctxd : Ctx1 (Name, Kind) ctxb
  kind : Kind
  cmd : Cmd kind

inferCtx : {k : Kind} -> Ty k -> Ctx
inferCtx (TVar str k) = [(str, k)]
inferCtx (TCoVar str k) = [(str, k)]
inferCtx Zero = []
inferCtx One = []
inferCtx (Not {op} p ty) = nub $ inferCtx ty
inferCtx (NAdd v) = nub $ join $ map inferCtx (map snd v)
inferCtx (NMult ns) = nub $ join $ map inferCtx ns
inferCtx (Mu str x) = delete (str, k) $ nub $ inferCtx x
inferCtx (Exists str x) = delete (str, k) $ nub $ inferCtx x
--inferCtx (ShiftL _) = ?inferCtx_missing_case_7
--inferCtx (ShiftR _) = ?inferCtx_missing_case_8

fromKinds : (ks : List a) -> (ctx ** Ctx1 a ctx)
fromKinds [] = ([] ** [])
fromKinds (x :: xs) = let (ctx ** ctx1) = fromKinds xs in
  (x :: ctx ** x ::: ctx1)

export infixr 9 +++
(+++) : (ctx' : List a) -> Ctx1 a ctx -> Ctx1 a (ctx' ++ ctx)
(+++) [] ctx1 = ctx1
(+++) (x :: xs) ctx1 = x ::: (xs +++ ctx1)

fromListX : {k : Kind} -> List (Name, Ty k) -> (g ** Ctx1 (Name, Kind) g)
fromListX [] = ([] ** [])
fromListX ((s, ty) :: xs) = let
  (ctx ** ctx1) = fromListX xs
  ctx' = inferCtx ty in
  (ctx' ++ ctx ** (s, k) :: ctx' +++ ctx1)

public export
toStruct : SigCmd -> StructSig
toStruct (k ** (str, lhs, rhs, cmd)) = let
  (ctxa ** ctxg) = fromListX lhs
  (ctxb ** ctxd) = fromListX rhs in
  Str ctxa ctxb ctxg ctxd k cmd

partial public export
Show StructSig where
  showPrec d (Str ctxa ctxb ctxg ctxd k cmd) = show ctxa ++ " " ++ show cmd
