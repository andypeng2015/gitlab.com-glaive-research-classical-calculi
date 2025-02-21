import ExpSubst.Simple.Derivation

import ExpSubst.Simple.Scoped as Scoped
import ExpSubst.Simple.SnocVect
import Data.Vect
import Data.List.Quantifiers
import Data.SnocList.Quantifiers

-- todo: "Ctx" should be a record, then getKind will be a projection

data CheckV : (gndn : Ctx) -> (dtys : All (const (Ty gndn.kind)) gndn.ctxd) -> Ty gndn.kind -> Value gndn -> Type where
  YesV : (gtys : All (const (Ty gndn.kind)) gndn.ctxg) -> (v : Value gndn (gtys, Yes tya, dtys) val) -> CheckV gndn dtys tya val

data CheckT : (gndn : Ctx) -> (dtys : All (const (Ty gndn.kind)) gndn.ctxd) -> Ty (gndn.kind) -> Term gndn -> Type where
  YesT : (gtys : All (const (Ty gndn.kind)) gndn.ctxg) -> (t : Term gndn (gtys, Yes tya, dtys) val) -> CheckT gndn dtys tya val

data SynthM : (gndn : Ctx) -> (dtys : All (const (Ty gndn.kind)) gndn.ctxd) -> Match gndn -> Type where
  YesM : (gtys : All (const (Ty gndn.kind)) gndn.ctxg) -> (ty : Ty (gndn.kind)) -> (m : Match gndn (gtys, Yes ty, dtys) match) -> SynthM gndn dtys match

data CheckC : (gndn : Ctx) -> (dtys : All (const (Ty gndn.kind)) gndn.ctxd) -> Cmd gndn -> Type where
  YesC : (gtys : All (const (Ty gndn.kind)) gndn.ctxg) -> (c : Cmd gndn (gtys, No, dtys) cmd) -> CheckC gndn dtys cmd

mutual
  checkCmd : (gndn : Ctx) -> (dtys : All (const (Ty gndn.kind)) gndn.ctxd)
          -> (cmd : Cmd gndn) -> Either String (CheckC gndn dtys cmd)
  checkCmd (Con g k d) dtys (C covg covd t m) = do ?x
--    YesM gtys1 ty m' <- synthMatch (Con g k d) dtys ?m'
--    YesT gtys2 t' <- checkTerm (Con g k d) dtys ty t
--    pure (YesC (gtys2 ++ gtys1) (C ?covn ?covty ?t'' ?m')) -- <- needs sync between gtys

  checkTerm :  (gndn : Ctx) -> (dtys : All (const (Ty gndn.kind)) gndn.ctxd)
          -> (ty : Ty (gndn.kind)) -> (trm : Term gndn) -> Either String (CheckT gndn dtys ty trm)
  checkTerm (Con g k d) dtys ty (Val x) = ?checkTerm_rhs_0
  checkTerm (Con g k d) dtys ty (Mu s cmd) = do
    (YesC gtys cmd') <- checkCmd (Con g k ((s, k)::d)) (ty :: dtys) cmd
    pure (YesT gtys $ Mu s cmd')

  checkValue :  (gndn : Ctx) -> (dtys : All (const (Ty gndn.kind)) gndn.ctxd)
          -> (ty : Ty (gndn.kind)) -> (val : Value gndn) -> Either String (CheckV gndn dtys ty val)
  checkValue (Con [< (s, k)] k []) [] ty Var = Right $ YesV [< ty] $ Var ty
  checkValue (Con [<] k []) [] ty Triv  = Right $ YesV [<] $ Triv
  checkValue (Con g k d) dtys ty (Pair x y) = ?checkValue_rhs_0
  checkValue (Con g k d) dtys ty (Inl x) = do
    (YesV gtys x') <- checkValue (Con g k d) dtys ty x
    pure (YesV gtys $ Inl x')
  checkValue (Con g k d) dtys ty (Inr x) = do
    (YesV gtys x') <- checkValue (Con g k d) dtys ty x
    pure (YesV gtys $ Inr x')
  checkValue (Con g k d) dtys ty (Neg x y)     = ?checkValue_rhs_4
  checkValue (Con g k d) dtys ty (Down x y)    = ?checkValue_rhs_5
  checkValue (Con g Set d) dtys ty (Lam l r x) = ?checkValue_rhs_6

  synthMatch : (gndn : Ctx) -> (dtys : All (const (Ty gndn.kind)) gndn.ctxd)
          -> (match : Match gndn) -> Either String (SynthM gndn dtys match)
  synthMatch (Con g k d) dtys (Mut s cmd) = do
    (YesC (gtys :< ty) cmd') <- checkCmd (Con (g :< (s, k)) k d) dtys cmd
    pure (YesM gtys ty (Mut s cmd'))
  synthMatch (Con g k d) dtys (MatP sa sb x) = ?synthMatch_rhs_1
  synthMatch (Con g k d) dtys (MatS sa sb x y) = ?synthMatch_rhs_2
  synthMatch (Con g k d) dtys (MatNeg x s y) = ?synthMatch_rhs_3
  synthMatch (Con g k d) dtys (MatDown x s y) = ?synthMatch_rhs_4
  synthMatch (Con g Set d) dtys (AppC x y) = ?synthMatch_rhs_5
  synthMatch (Con [<] k [(s, k)]) [x] CoVar = Right $ YesM [<] x $ CoVar x
