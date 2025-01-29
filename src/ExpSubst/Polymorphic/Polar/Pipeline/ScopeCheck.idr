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

%hide Ctxs.Ctx1.infixr.(:::)

-- by now we've checked k, so we don't need the inner one from TVar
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
--  x' <- checkTy x a b
--  y' <- checkTy y a b
  pure (Variant ?xs')
checkTy k (NMult xs) a b = do
--  x' <- checkTy x a b
--  y' <- checkTy y a b
  pure (NTen ?xss')
checkTy Set (Mu name x) a b = do
  x' <- checkTy Set x ((name, Set)::a) b
  pure (Mu name ?x'')
checkTy Set (Exists name x) a b = do
  x' <- checkTy Set x ((name, Set)::a) b
  pure (Exists name x')
checkTy Op (Mu _ _) _ _     = ?checkTy_missing_case_1
checkTy Op (Exists _ _) _ _ = ?checkTy_missing_case_2
checkTy k (Not {op} prf ty) a b = do
  ty' <- checkTy op ty a b
  pure (Not prf ty')

--isIxElem : String -> (env : List StructSig) -> Either String (lx ** yx ** (i ** IxElem {x=lx, y=yx} i (f env)))
--isIxElem str [] = Left "No"
--isIxElem str (Str n ctxa ctxb ctxg ctxd kind cmd :: xs) with (decEq str n)
--  isIxElem n (Str n ctxa ctxb ctxg ctxd kind cmd :: xs) | (Yes Refl) = Right (ctxa ** ctxb ** (ctxg, kind, ctxd) ** Z)
--  isIxElem str (Str n ctxa ctxb ctxg ctxd kind cmd :: xs) | (No _)  with (isIxElem str xs)
--    isIxElem str (Str name ctxa ctxb ctxg ctxd kind cmd :: xs) | (No _) | (Right (lx ** yx ** i ** xxs)) = Right (lx ** yx ** i ** S {x=lx, y=yx, b=(ctxg, kind, ctxd)} xxs)
--    isIxElem str (Str n ctxa ctxb ctxg ctxd kind cmd :: xs) | (No _) | (Left no) = Left no

findElems : {nms : List _} -> {hctx : List.All.All _ nms} -> (n : String) -> (cs : LowerTriangular hctx)
  -> Either String (r : (String, Ctx, Ctx) ** rec ** IxElem {p = NCtxs, z=fst r, x= fst $ snd r, y=snd $ snd r} rec hctx) -- (IxElem {p = NCtxs} (MkNCtxs x y z) hctx)
findElems n [<] = Left $ "Cmd variable " ++ n ++ " not found"
findElems {nms= (s, (nx, mx))::vs} {hctx=(MkNCtxs k g d)::as} n ((:<) {s, k} env cmd) with (decEq n s)
  findElems {nms= (s, (nx, mx))::vs} {hctx=(MkNCtxs k g d)::as} n ((:<) {s = n, k} env cmd) | (Yes Refl)
    = Right $ ((n, (nx, mx)) ** MkNCtxs k g d ** Z)
  findElems n ((:<) {s = s, k} env cmd) | (No contra) = ?argh_1

public export
env1' : Value hctx g k d -> BiEnv2 hctx IdEnv ((name, k) :: g) g d d
env1' c = Env2 (\case
  Here => c
  There t => Var t) CoVar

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

-- test value
--      pure (Let (believe_me (SOAT.C (Val $ Var Here) (CoVar Here))) (env1' v'))

    (With1 x y z) => ?x0s_2
    (Let2 x y z w v) => ?x0s_3
--    (VarC str) => Left $ "look for var " ++ str ++ " in " ++ show env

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

  checkValue : {g, d : Ctx} -> {k : Kind} -> (str : Ctxs (g, d)) -> Raw.Value k -> (cs : LowerTriangular hctx)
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

    (Inl x) => ?ox_2
    (Inr x) => ?ox_3
    Triv => Right Triv
    (In x) => ?ox_5
    (Pack x y) => ?packs
    (Neg prf v) => do
      v' <- checkValue (MkCtxs kind ctxg ctxd) v env
      pure ?sssn --(Neg prf v')

    (Down x y) => ?ox_8

  checkCoTerm : {g, d : Ctx} -> (str : Ctxs (g, d)) -> Raw.CoTerm k -> (cs : LowerTriangular hctx)
          -> Either String (Match hctx str.ctxg str.kind str.ctxd)
  checkCoTerm (MkCtxs kind ctxg ctxd) m env = case m of
    (CoVar n) => case isElem1 (n, kind) ctxd of
      (Just prf) => Right $ CoVar prf
      Nothing => Left $ "CoVariable " ++ n ++ " not found"

    Empty => ?x0000_1
    (Mut x y) => ?x0000_2
    (Split xs x) => ?x0000_3
    (Case xs) => ?x0000_4
    (AppC x y) => ?x0000_5
    (Out x name y) => ?x0000_6
    (Unpack x name y) => ?x0000_7
    (MatNeg x (name, a) y) => ?matnegs
    (MatDown x (name, a) y) => ?matnegsdown

checkCmdStructs : {xs : List (String, (Ctx, Ctx))} -> (structs : List.All.All StructSig xs)
                -> Either String (LowerTriangular {nms=xs} (strToCtxs structs))
checkCmdStructs [] = Right Lin
checkCmdStructs {xs = (name, g, d)::xs} (Str kind ctxg ctxd cmd :: env) = do
  env' <- checkCmdStructs env
  cmd' <- checkCmd (MkCtxs kind ctxg ctxd) cmd env'
  pure ((:<) env' cmd')


public export
checkCmdStructs1 : {n : Name} -> {g, d : Ctx} -> {xs : List (String, (Ctx, Ctx))} -> (strs : All StructSig ((n, g, d) ::: xs))
                -> Either String
                    (LowerTriangular1 {nms=((n, g, d) ::: xs)} (MkNCtxs (head strs).kind (head strs).ctxg (head strs).ctxd ::: strToCtxs (tail strs)))
checkCmdStructs1 (Str kind ctxg ctxd cmd ::: env) = do
  env' <- checkCmdStructs env
  cmd' <- checkCmd (MkCtxs kind ctxg ctxd) cmd env'
  pure (env' ::< cmd')
