module ExpSubst.Polymorphic.Polar.Pipeline.StructureCtx

import ExpSubst.Polymorphic.Polar.Raw
--import ExpSubst.Polymorphic.Polar.Pipeline.Parser.Parser
import ExpSubst.Polymorphic.Polar.Pipeline.Parser.Ty
import ExpSubst.Polymorphic.Polar.Ty
import ExpSubst.Polymorphic.Polar.Term as Core

import ExpSubst.Polymorphic.Polar.Kind
import ExpSubst.Polymorphic.Polar.Ctx
import Data.List1
import Data.List1.Quantifiers as List1
import Data.List
import Data.List.Quantifiers as List
import ExpSubst.Polymorphic.Polar.Pipeline.Parser.Parser

import ExpSubst.Polymorphic.Polar.SOAT
import Data.Singleton

import Ctxs.Ctx1

%hide Data.List1.infixr.(:::)
%default total

-- This module exists to turn the result of parsing command signatures into a more structured form

public export
record StructSig (ctx : BiContext) where
  constructor Str
  kind : Kind
  ctxg : Ctx1 (Name, Kind) ctx.fwdContext
  ctxd : Ctx1 (Name, Kind) ctx.bwdContext
  cmd : Cmd kind

public export
{rec : BiContext} -> Show (StructSig rec) where
  show {rec = MkBicontext x y z} (Str kind ctxg ctxd cmd) = show cmd

public export
toCtxs : {n : String} -> StructSig bi -> Ctxs (bi.fwdContext, bi.bwdContext)
toCtxs (Str kind ctxg ctxd cmd) = MkCtxs kind ctxg ctxd

public export
inferTyCtx : {k : Kind} -> Ty k -> Ctx
inferTyCtx (TVar str k) = [(str, k)]
inferTyCtx (TCoVar str k) = [(str, k)]
inferTyCtx Zero = []
inferTyCtx One = []
inferTyCtx (Not {op} p ty) = nub $ inferTyCtx ty
inferTyCtx (NAdd v) = assert_total $ nub $ join $ map inferTyCtx (map snd v)
inferTyCtx (NMult ns) = assert_total $ nub $ join $ map inferTyCtx ns
inferTyCtx (Mu str x) = delete (str, k) $ nub $ inferTyCtx x
inferTyCtx (Exists str x) = delete (str, k) $ nub $ inferTyCtx x
--inferTyCtx (ShiftL _) = inferTyCtx_missing_case_7
--inferTyCtx (ShiftR _) = inferTyCtx_missing_case_8

fromKinds : (ks : List a) -> (ctx ** Ctx1 a ctx)
fromKinds [] = ([] ** [])
fromKinds (x :: xs) = let (ctx ** ctx1) = fromKinds xs in
  (x :: ctx ** x ::: ctx1)

export infixr 9 +++
(+++) : (ctx' : List a) -> Ctx1 a ctx -> Ctx1 a (ctx' ++ ctx)
(+++) [] ctx1 = ctx1
(+++) (x :: xs) ctx1 = x ::: (xs +++ ctx1)

public export
mapTyCtx : {k : Kind} -> List (Name, Ty k) -> List (Name, Kind)
mapTyCtx [] = []
mapTyCtx ((s, ty) :: xs) = inferTyCtx ty ++ mapTyCtx xs

fromListX' : {k : Kind} -> (ctxRaw : List (Name, Ty k)) -> Ctx1 (String, Kind) (mapTyCtx ctxRaw)
fromListX' [] = []
fromListX' ((s, ty) :: xs) = (s, k) :: inferTyCtx ty +++ fromListX' xs

public export
CmdToBiCxt : SigCmd -> BiContext
CmdToBiCxt x = MkBicontext x.name (mapTyCtx x.ctxg) (mapTyCtx x.ctxd)

public export
toStruct : (s : SigCmd) -> StructSig (CmdToBiCxt s)
toStruct (Sig name kind ctxg ctxd cmdRaw) =
  Str kind (fromListX' ctxg) (fromListX' ctxd) cmdRaw

public export
mapSigs : List SigCmd -> List (String, (List (String, Kind), List (String, Kind)))
mapSigs [] = []
mapSigs (x :: xs) = (x.name, mapTyCtx x.ctxg, mapTyCtx x.ctxd) :: mapSigs xs

public export
toStructs : (cs : List SigCmd) -> All StructSig (map CmdToBiCxt cs)
toStructs [] = []
toStructs (x :: xs) = toStruct x :: toStructs xs

export
toStructs1 : (cs : List1 SigCmd) ->
             All StructSig (map CmdToBiCxt cs)
toStructs1 (head ::: tail) = toStruct head ::: toStructs tail

public export
StructSigToNCtx : StructSig x -> NCtxs x
StructSigToNCtx x = MkNCtxs x.kind x.ctxg x.ctxd

public export
mapAll : (f : {0 x : a} -> p x -> q x) -> List.All.All p l -> List.All.All q l
mapAll f [] = []
mapAll f (p::pl) = f p :: mapAll f pl

public export
strToCtxs : List.All.All StructSig xs -> List.All.All NCtxs xs
strToCtxs xs = mapAll StructSigToNCtx xs

-- public export
-- strToCtxs1 : {xs : List (Name, Ctx, Ctx)} -> All StructSig ((n, g, d) ::: xs) -> All NCtxs ((n, g, d) ::: xs)
-- strToCtxs1 (rec ::: rs) = MkNCtxs rec.kind rec.ctxg rec.ctxd ::: strToCtxs rs

public export
head : All p (x ::: xs) -> p x
head (px ::: env) = px

public export
(.head) : {0 xs : List1 a} -> All p xs -> p (head xs)
(.head) (px ::: env) = px

public export
tail : All p (x ::: xs) -> All p xs
tail (px ::: env) = env
