module ExpSubst.Polymorphic.Polar.Pipeline.ScopeCheck

import ExpSubst.Polymorphic.Polar.Raw as Raw
import ExpSubst.Polymorphic.Polar.Kind
import ExpSubst.Polymorphic.Polar.Ty
import ExpSubst.Polymorphic.Polar.Term
import ExpSubst.Polymorphic.Polar.Pipeline.Parser.Parser
import ExpSubst.Polymorphic.Polar.Pipeline.StructureCtx
import ExpSubst.Polymorphic.Polar.SOAT
import Data.List.Elem
import Decidable.Equality
import Ctxs.Ctx1
import ExpSubst.Polymorphic.Polar.Ctx
import Data.List1
import Data.List.Quantifiers as List
import Data.List1.Quantifiers as List1
import Ctxs.Triangular
import Ctxs.SubList

import Data.Vect

%hide Ctxs.Ctx1.infixr.(:::)

trav : (Ty k -> Either String (Ty a k b)) -> List (String, Ty k) -> Either String (List (String, Ty a k b))
trav f ns = traverse (\(l, r) => do
  v <- f r
  pure (l, v)) ns

-- by now we've checked k, so we don't need the inner one from TVar.
checkTy : (k : Kind) -> Raw.Ty k -> (a, b : Ctx) -> Either String (Ty a k b)
checkTy k (TVar str k) a b = case isElem (str, k) a of
  (Yes prf) => Right $ (TVar prf)
  (No contra) => Left $ "Type Variable " ++ str ++ " not found"
checkTy k (TCoVar str k) a b = case isElem (str, k) b of
  (Yes prf) => Right $ TCoVar prf
  (No contra) => Left $ "Type CoVariable " ++ str ++ " not found"
checkTy k Zero a b = Right Zero
checkTy k One a b = Right One
checkTy k (NAdd xs) a b = do
  tys <- trav (\x => checkTy k x a b) xs
  pure (Variant tys)
checkTy k (NMult xs) a b = do
  tys <- traverse (\x => checkTy k x a b) xs
  pure (NTen $ fromList tys)
checkTy Set (Mu name x) a b = do
  x' <- checkTy Set x ((name, Set)::a) b
  pure (Mu name x')
checkTy Set (Exists name x) a b = do
  x' <- checkTy Set x ((name, Set)::a) b
  pure (Exists name x')
checkTy Op (Mu name x) a b     = do
  x' <- checkTy Op x a ((name, Op)::b)
  pure (Nu name x')
checkTy Op (Exists name x) a b = do
  x' <- checkTy Op x a ((name, Op)::b)
  pure (Forall name x')
checkTy k (Not {op} prf ty) a b = do
  ty' <- checkTy op ty a b
  pure (Not prf ty')

findElems : {nms : List _} -> {hctx : List.All.All _ nms} -> (n : String) -> (cs : LowerTriangular hctx)
  -> Either String (r : (String, Ctx, Ctx) ** rec ** IxElem {p = NCtxs, z=fst r, x= fst $ snd r, y=snd $ snd r} rec hctx) -- (IxElem {p = NCtxs} (MkNCtxs x y z) hctx)
findElems n [<] = Left $ "Cmd variable " ++ n ++ " not found"
findElems {nms= (s, (nx, mx))::vs} {hctx=(MkNCtxs k g d)::as} n ((:<) {s, k} env cmd) with (decEq n s)
  findElems {nms= (s, (nx, mx))::vs} {hctx=(MkNCtxs k g d)::as} n ((:<) {s = n, k} env cmd) | (Yes Refl)
    = Right $ ((n, (nx, mx)) ** MkNCtxs k g d ** Z)
  findElems n ((:<) {s = s, k} env cmd) | (No _) with (findElems n env)
    findElems n ((:<) {s = s, k} env cmd) | (No _) | (Left no) = Left no
    findElems n ((:<) {s = s, k} env cmd) | (No _) | (Right ((fst ** (snd ** prf)))) = Right (fst ** snd ** S prf)

public export
env1' : Value hctx g k d -> BiEnv2 hctx IdEnv ((name, k) :: g) g d d
env1' c = Env2 (\case
  Here => c
  There t => Var t) CoVar

env2' : Value hctx g k1 d -> Value hctx g k2 d -> BiEnv2 hctx IdEnv ((n1, k1) :: ((n2, k2) :: g)) g d d
env2' v1 v2 = Env2 (\case
  Here => v1
  There Here => v2
  (There (There t)) => Var t) CoVar

-- TODO: uses massive believe_me hack
mutual
  checkCmd : {nms : List _} -> {hctx : List.All.All _ nms} -> {g, d : Ctx} -> (str : Ctxs (g, d)) -> Cmd str.kind -> (cs : LowerTriangular hctx)
          -> Either String (Cmd hctx (MkCtxs str.kind str.ctxg str.ctxd))
  checkCmd (MkCtxs kind ctxg ctxd) cmdX env = case cmdX of

    (C x y) => do
      x' <- checkTerm (MkCtxs kind ctxg ctxd) x env
      y' <- checkCoTerm (MkCtxs kind ctxg ctxd) y env
      pure (C x' y')

    (Let (name, ty) v c) => do
      ty' <- checkTy kind ty g d
      v' <- checkValue (MkCtxs kind ctxg ctxd) v env
      c' <- checkCmd (MkCtxs kind ((name, kind)::ctxg) ctxd) c env
      pure (Let c' (env1' v'))
    (Let2 (name1, ty1) (name2, ty2) v1 v2 c) => do
        ty1' <- checkTy kind ty1 g d
        ty2' <- checkTy kind ty2 g d
        v1' <- checkValue (MkCtxs kind ctxg ctxd) v1 env
        v2' <- checkValue (MkCtxs kind ctxg ctxd) v2 env
        c' <- checkCmd (MkCtxs kind ((name1, kind)::(name2, kind)::ctxg) ctxd) c env
        pure (SOAT.Let c' (env2' v1' v2'))

    (With1 x y z) => ?x0s_2

    (VarC str) => case findElems str env of
      (Left x) => Left x
      (Right (a ** b ** c)) => Right $ believe_me $ VarC c

  checkTerm : {nms : List _} -> {hctx : List.All.All _ nms} -> {g, d : Ctx} -> (str : Ctxs (g, d)) -> Raw.Term str.kind -> (cs : LowerTriangular hctx)
          -> Either String (Term hctx str.ctxg str.kind str.ctxd)
  checkTerm ctx (Val v) env = do
    v' <- checkValue ctx v env
    pure (Val v')
  checkTerm (MkCtxs kind ctxg ctxd) (Mu' (name, ty) cmd) env = do
    ty' <- checkTy kind ty g d
    cmd' <- checkCmd (MkCtxs kind ctxg ((name, kind) :: ctxd)) cmd env
    pure (Mu name ty' cmd')
  checkValue :  {nms : List _} -> {hctx : List.All.All _ nms} -> {g, d : Ctx} -> (str : Ctxs (g, d)) -> Raw.Value str.kind -> (cs : LowerTriangular hctx)
          -> Either String (Value hctx str.ctxg str.kind str.ctxd)
  checkValue (MkCtxs kind ctxg ctxd) v env = case v of
    (Var n) => case isElem1 (n, kind) ctxg of
      (Just prf) => Right $ Var {s=n} prf
      Nothing => Left $ "Variable " ++ n ++ " not found in " ++ show g
    (Pairs (x::y::xs)) => do
      x' <- checkValue (MkCtxs kind ctxg ctxd) x env
      y' <- checkValue (MkCtxs kind ctxg ctxd) y env
      pure (Pair x' y')
    (Pairs ps) => Left $ "unimplemented pairs " ++ show ps
    (Inl x) => do
      x' <- checkValue (MkCtxs kind ctxg ctxd) x env
      pure (Inl x')
    (Inr x) => do
      x' <- checkValue (MkCtxs kind ctxg ctxd) x env
      pure (Inr x')
    (In x) => do
      x' <- checkValue (MkCtxs kind ctxg ctxd) x env
      pure (In x')
    Triv => Right Triv
    (Pack ty val) => do
      ty' <- checkTy kind ty g d
      v' <- checkValue (MkCtxs kind ctxg ctxd) v env
      pure (Pack ty' v')
    (Neg {op} prf v) => do
      v' <- checkValue (MkCtxs op ctxg ctxd) v env
      pure (SOAT.Neg prf v')
    (Down {op} prf v) => do
      v' <- checkCoTerm (MkCtxs op ctxg ctxd) v env
      pure (SOAT.Down prf v')

  checkCoTerm : {g, d : Ctx} ->  {nms : List _} -> {hctx : List.All.All _ nms}
          -> (str : Ctxs (g, d)) -> Raw.CoTerm str.kind -> (cs : LowerTriangular hctx)
          -> Either String (Match hctx str.ctxg str.kind str.ctxd)
  checkCoTerm (MkCtxs kind ctxg ctxd) m env = case m of
    (CoVar n) => case isElem1 (n, kind) ctxd of
      (Just prf) => Right $ CoVar prf
      Nothing => Left $ "CoVariable " ++ n ++ " not found"
    (Mut (s, ty) c) => do
      ty' <- checkTy kind ty g d
      c' <- checkCmd (MkCtxs kind ((s, kind) :: ctxg) ctxd) c env
      pure (Mut s ty' c')
    (Split ((n1, ty1)::(n2, ty2)::Nil) c) => do
      ty1' <- checkTy kind ty1 g d
      ty2' <- checkTy kind ty2 g d
      c' <- checkCmd (MkCtxs kind ((n1, kind) :: (n2, kind) :: ctxg) ctxd) c env
      pure (MatP n1 n2 ty1' ty2' c')
    (Case ((n1, ty1, c1)::(n2, ty2, c2)::Nil)) => do
      ty1' <- checkTy kind ty1 g d
      ty2' <- checkTy kind ty2 g d
      c1' <- checkCmd (MkCtxs kind ((n1, kind) :: ctxg) ctxd) c1 env
      c2' <- checkCmd (MkCtxs kind ((n2, kind) :: ctxg) ctxd) c2 env
      pure (MatS n1 n2 ty1' ty2' c1' c2')
    (Split xs x) => Left "N-ary pairs not implemented"
    (Case xs) => Left "N-ary sums not implemented"
    (Out (sf, ty) k c) => do
      ty' <- checkTy kind ty ((k, kind)::g) d
      c' <- checkCmd (MkCtxs kind ((sf, kind) :: ctxg) ctxd) c env
      pure (Out sf k ty' c')
    (Unpack (sf, ty) k c) => do
      ty' <- checkTy kind ty ((k, kind)::g) d
      c' <- checkCmd (MkCtxs kind ((sf, kind) :: (k, kind) ::: ctxg) ctxd) c env
      pure (SOAT.Unpack sf k ty' c')
    (MatNeg {op} prf (name, ty) c) => do
      ty' <- checkTy op ty g d
      c' <- checkCmd (MkCtxs op ((name, op) :: ctxg) ctxd) c env
      pure (MatNeg prf name ty' c')
    (MatDown {op} prf (name, ty) c) => do
      ty' <- checkTy op ty g d
      c' <- checkCmd (MkCtxs op ctxg ((name, op) :: ctxd)) c env
      pure (SOAT.MatDown prf name ty' c')
--    (AppC v m) => do
--      z' <- checkValue (MkCtxs kind ctxg ctxd) v env
--      w' <- checkCoTerm (MkCtxs kind ctxg ctxd) m env
--      pure (AppC z' w')

checkCmdStructs : {xs : List (String, (Ctx, Ctx))} -> (structs : List.All.All StructSig xs)
                -> Either String (LowerTriangular {nms=xs} (strToCtxs structs))
checkCmdStructs [] = Right Lin
checkCmdStructs {xs = (name, g, d)::xs} (Str kind ctxg ctxd cmd :: env) = do
  env' <- checkCmdStructs env
  cmd' <- checkCmd (MkCtxs kind ctxg ctxd) cmd env'
  pure ((:<) env' cmd')


export
checkCmdStructs1 : {n : Name} -> {g, d : Ctx} -> {xs : List (String, (Ctx, Ctx))} ->
                   (strs : All StructSig ((n, g, d) ::: xs)) ->
                   Either String
                    (LowerTriangular1 {nms=((n, g, d) ::: xs)} (MkNCtxs (head strs).kind (head strs).ctxg (head strs).ctxd ::: strToCtxs (tail strs)))
checkCmdStructs1 (Str kind ctxg ctxd cmd ::: env) = do
  env' <- checkCmdStructs env
  cmd' <- checkCmd (MkCtxs kind ctxg ctxd) cmd env'
  pure (env' ::< cmd')
