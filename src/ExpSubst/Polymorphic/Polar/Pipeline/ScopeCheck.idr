module ExpSubst.Polymorphic.Polar.Pipeline.ScopeCheck

import ExpSubst.Polymorphic.Polar.Raw as Raw
import ExpSubst.Polymorphic.Polar.Kind
import ExpSubst.Polymorphic.Polar.Ty
import ExpSubst.Polymorphic.Polar.Term
import ExpSubst.Polymorphic.Polar.Pipeline.Parser.Parser
import ExpSubst.Polymorphic.Polar.Pipeline.StructureCtx
import Data.List.Elem
import Decidable.Equality
import Ctxs.Ctx1
import Data.Vect
import Data.Vect.Quantifiers

%hide Data.List1.infixr.(:::)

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
checkTy Set (Mu s x) a b = do
  x' <- checkTy Set x ((s, Set)::a) b
  pure (Mu s ?x'')
checkTy Set (Exists s x) a b = do
  x' <- checkTy Set x ((s, Set)::a) b
  pure (Exists s x')
checkTy Op (Mu _ _) _ _ = ?checkTy_missing_case_1
checkTy Op (Exists _ _) _ _ = ?checkTy_missing_case_2
checkTy k (Not {op} prf ty) a b = do
  ty' <- checkTy op ty a b
  pure (Not prf ty')

mutual
  public export
  checkCmd : {k : Kind} -> Raw.Cmd k -> (a, b : Ctx) -> (g : Ctx a) -> (d : Ctx b) -> Either String (Cmd k g d)
  checkCmd (C x y) a b g d = do
    x' <- checkTerm x a b g d
    y' <- checkCoTerm y a b g d
    pure (C x' y')
  checkCmd (With1 _ _ _) _ _ _ _ = ?checkCmd_missing_case_1

  checkCmd (Let (s, ty) v c) a b g d = do
    ty' <- checkTy k ty a b
    v' <- checkValue v a b g d
    c' <- checkCmd c a b ((s, k)::g) d
    pure (Let c' (env1 v'))
  checkCmd (Let2 x y z w v) a b g d = ?oh_2

  checkTerm : {k : Kind} -> Raw.Term k -> (a, b : Ctx) -> (g : Ctx a) -> (d : Ctx b) -> Either String (Term g k d)
  checkTerm (Val x) a b g d = do
    x' <- checkValue x a b g d
    pure (Val x')
  checkTerm (Mu' (s, ty) c) a b g d = do
    ty' <- checkTy k ty a b
    c' <- checkCmd c a b g ((s, k) :: d)
    pure (Mu s ty' c')

  checkValue : {k : Kind} -> Raw.Value k -> (a, b : Ctx) -> (g : Ctx a) -> (d : Ctx b) -> Either String (Value g k d)
  checkValue (Var str) a b g d = case isElem1 (str, k) g of
    (Just prf) => Right $ Var prf
    Nothing => Left $ "Variable " ++ str ++ " not found in " ++ show g
  checkValue (Pairs (x::y::xs)) a b g d = do
    x' <- checkValue x a b g d
    y' <- checkValue y a b g d
    pure (Pair x' y')
  checkValue (Pairs ps) a b g d = Left $ "unimplemented pairs " ++ show ps
  checkValue (Inl x) a b g d    = ?v1_2
  checkValue (Inr x) a b g d    = ?v1_3
  checkValue Triv a b g d       = Right Triv
  checkValue (In x) a b g d     = ?v1_5
  checkValue (Down prf x) a b g d     = ?sv1_5
  checkValue (Pack x y) a b g d = ?v1_6
  checkValue (Neg prf v) a b g d = do
    v' <- checkValue v a b g d
    pure (Neg prf v')
  checkCoTerm : {k : Kind} -> Raw.CoTerm k -> (a, b : Ctx) -> (g : Ctx a) -> (d : Ctx b) -> Either String (Match g k d)
  checkCoTerm (CoVar str) a b g d = case isElem1 (str, k) d of
    (Just prf) => Right $ CoVar prf
    Nothing => Left $ "CoVariable " ++ str ++ " not found"
  checkCoTerm Empty a b g d        = ?m1_1
  checkCoTerm (Mut x y) a b g d    = ?m1_2
  checkCoTerm (Split xs x) a b g d = ?m1_3
  checkCoTerm (Case xs) a b g d    = ?m1_4
  checkCoTerm (AppC x y) a b g d   = ?m1_5
  checkCoTerm (Out x s y) a b g d  = ?m1_6
  checkCoTerm (Unpack x s y) a b g d = ?m1_7

public export
checkCmdStruct : (s : StructSig) -> Either String (Cmd s.kind s.ctxg s.ctxd)
checkCmdStruct (Str ctxa ctxb ctxg ctxd k cmd) = checkCmd cmd ctxa ctxb ctxg ctxd
