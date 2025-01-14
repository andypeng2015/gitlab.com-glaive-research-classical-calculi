module ExpSubst.Polymorphic.Polar.Pipeline.StructureCtx

import ExpSubst.Polymorphic.Polar.Raw
import ExpSubst.Polymorphic.Polar.Pipeline.Parser.Parser
import ExpSubst.Polymorphic.Polar.Pipeline.Parser.Ty
import ExpSubst.Polymorphic.Polar.Ty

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

inferKind : Ty -> Kind 
inferKind (TVar (s, k)) = k 
inferKind (TCoVar (s, k)) = k 
inferKind Zero = ?k1_2 
inferKind One = ?k1_3 
inferKind True = ?k1_4 
inferKind False = ?k1_5 
inferKind (Variant xs) = ?k1_6 
inferKind (Record xs) = ?k1_7 
inferKind (NTen xs) = ?k1_8 
inferKind (NPar xs) = ?k1_9 
inferKind (Mu str x) = ?k1_10 
inferKind (Nu str x) = ?k1_11 
inferKind (Exists str x) = ?k1_12 
inferKind (Forall str x) = ?k1_13 
inferKind (NotL x) = ?k1_14 
inferKind (NotR x) = ?k1_15 
inferKind (ShiftL x) = ?k1_16 
inferKind (ShiftR x) = ?k1_17 


inferCtx : Ty -> Ctx  
inferCtx (TVar str) = [str]
inferCtx (TCoVar str) = [str]
inferCtx Zero = []
inferCtx One = []
inferCtx (Variant v) = ?vs --nub $ inferCtx x ++ inferCtx y
inferCtx (NTen ns) = ?xxx --nub $ inferCtx x ++ inferCtx y
inferCtx (Mu str x) = ?ax --delete str $ nub $ inferCtx x
inferCtx (Nu str x) = ?bx --delete str $ nub $ inferCtx x
inferCtx (Exists str x) = ?cx -- delete str $ nub $ inferCtx x
inferCtx (Forall str x) = ?cxx -- delete str $ nub $ inferCtx x
inferCtx True = ?inferCtx_missing_case_1
inferCtx False = ?inferCtx_missing_case_2
inferCtx (Record _) = ?inferCtx_missing_case_3
inferCtx (NPar _) = ?inferCtx_missing_case_4
inferCtx (NotL _) = ?inferCtx_missing_case_5
inferCtx (NotR _) = ?inferCtx_missing_case_6
inferCtx (ShiftL _) = ?inferCtx_missing_case_7
inferCtx (ShiftR _) = ?inferCtx_missing_case_8

fromKinds : (ks : List a) -> (ctx ** Ctx1 {b=a} a ctx) 
fromKinds [] = ([] ** [])
fromKinds (x :: xs) = let (ctx ** ctx1) = fromKinds xs in 
  (x :: ctx ** x ::: ctx1)

export infixr 9 +++ 
(+++) : (ctx' : List a) -> Ctx1 a ctx -> Ctx1 a (ctx' ++ ctx)
(+++) [] ctx1 = ctx1 
(+++) (x :: xs) ctx1 = x ::: (xs +++ ctx1) 

fromListX : List (Name, Ty) -> (g ** Ctx1 {b=(Name, Kind)} (Name, Kind) g) 
fromListX [] = ([] ** []) 
fromListX ((s, ty) :: xs) = let 
  (ctx ** ctx1) = fromListX xs 
  k = inferKind ty 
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
