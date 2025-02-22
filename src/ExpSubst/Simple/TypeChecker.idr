import ExpSubst.Simple.Derivation

import ExpSubst.Simple.Scoped as Scoped
import ExpSubst.Simple.SnocVect
import Data.Vect
import Data.List.Quantifiers
import Data.SnocList.Quantifiers

data CheckV : (gndn : Ctx k) -> (dtys : All (const (Ty k)) gndn.ctxd) -> Ty k -> Value gndn -> Type where
  YesV : (gtys : All (const (Ty k)) gndn.ctxg) -> (v : Value gndn (gtys, Yes tya, dtys) val) -> CheckV gndn dtys tya val

data CheckT : (gndn : Ctx k) -> (dtys : All (const (Ty k)) gndn.ctxd) -> Ty k -> Term gndn -> Type where
  YesT : (gtys : All (const (Ty k)) gndn.ctxg) -> (t : Term gndn (gtys, Yes tya, dtys) val) -> CheckT gndn dtys tya val

data SynthM : (gndn : Ctx k) -> (dtys : All (const (Ty k)) gndn.ctxd) -> Match gndn -> Type where
  YesM : (gtys : All (const (Ty k)) gndn.ctxg) -> (ty : Ty k) -> (m : Match gndn (gtys, Yes ty, dtys) match) -> SynthM gndn dtys match

data CheckC : (gndn : Ctx k) -> (dtys : All (const (Ty k)) gndn.ctxd) -> Cmd gndn -> Type where
  YesC : (gtys : All (const (Ty k)) gndn.ctxg) -> (c : Cmd gndn (gtys, No, dtys) cmd) -> CheckC gndn dtys cmd

mutual
  checkCmd : (gndn : Ctx k) -> (dtys : All (const (Ty k)) gndn.ctxd)
          -> (cmd : Cmd gndn) -> Either String (CheckC gndn dtys cmd)
  checkCmd (Con g d) dtys (C (ProConv cov t m)) = do ?x
--    YesM gtys1 ty m' <- synthMatch (Con g k) dtys ?m'
--    YesT gtys2 t' <- checkTerm (Con g k) dtys ty t
--    pure (YesC (gtys2 ++ gtys1) (C ?covn ?covty ?t'' ?m')) -- <- needs sync between gtys

  checkTerm :  (gndn : Ctx k) -> (dtys : All (const (Ty k)) gndn.ctxd)
          -> (ty : Ty k) -> (trm : Term gndn) -> Either String (CheckT gndn dtys ty trm)
  checkTerm (Con g d) dtys ty (Val x) = ?checkTerm_rhs_0
  checkTerm (Con g d) dtys ty (Mu s cmd) = do
    (YesC gtys cmd') <- checkCmd (Con g ((s, k)::d)) (ty :: dtys) cmd
    pure (YesT gtys $ Mu s cmd')

  checkValue :  (gndn : Ctx k) -> (dtys : All (const (Ty k)) gndn.ctxd)
          -> (ty : Ty k) -> (val : Value gndn) -> Either String (CheckV gndn dtys ty val)
  checkValue (Con [< (s, k)] []) [] ty Var = Right $ YesV [< ty] $ Var ty
  checkValue (Con [<] []) [] ty Triv  = Right $ YesV [<] $ Triv
  checkValue (Con g k) dtys ty (Pair cov) = ?checkValue_rhs_0
  checkValue (Con g k) dtys ty (Inl x) = do
    (YesV gtys x') <- checkValue (Con g k) dtys ty x
    pure (YesV gtys $ Inl x')
  checkValue (Con g k) dtys ty (Inr x) = do
    (YesV gtys x') <- checkValue (Con g k) dtys ty x
    pure (YesV gtys $ Inr x')
  checkValue (Con g k) dtys ty (Neg x y)   = ?checkValue_rhs_4
  checkValue (Con g k) dtys ty (Down x y)  = ?checkValue_rhs_5
  checkValue (Con g d) dtys ty (Lam l r x) = ?checkValue_rhs_6

  synthMatch : (gndn : Ctx k) -> (dtys : All (const (Ty k)) gndn.ctxd)
          -> (match : Match gndn) -> Either String (SynthM gndn dtys match)
  synthMatch (Con g d) dtys (Mut s cmd) = do
    (YesC (gtys :< ty) cmd') <- checkCmd (Con (g :< (s, k)) d) dtys cmd
    pure (YesM gtys ty (Mut s cmd'))
  synthMatch (Con g k) dtys (MatP sa sb x) = ?synthMatch_rhs_1
  synthMatch (Con g k) dtys (MatS sa sb x y) = ?synthMatch_rhs_2
  synthMatch (Con g k) dtys (MatNeg x s y) = ?synthMatch_rhs_3
  synthMatch (Con g k) dtys (MatDown x s y) = ?synthMatch_rhs_4
  synthMatch (Con g d) dtys (AppC x y) = ?synthMatch_rhs_5
  synthMatch (Con [<] [(s, k)]) [x] CoVar = Right $ YesM [<] x $ CoVar x
