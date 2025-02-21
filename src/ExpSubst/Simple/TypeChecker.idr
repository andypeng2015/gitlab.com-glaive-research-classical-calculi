import ExpSubst.Simple.Derivation

import ExpSubst.Simple.Scoped as Scoped
import ExpSubst.Simple.SnocVect
import Data.Vect

-- todo: "Ctx n m" should be a record, then getKind will be a projection

data CheckV : (gndn : Ctx n m) -> (dtys : Vect m (Ty (getKind gndn))) -> Ty (getKind gndn) -> Value gndn -> Type where
  YesV : (gtys : SnocVect n (Ty (getKind gndn))) -> (v : Value gndn (gtys, Yes tya, dtys) val) -> CheckV gndn dtys tya val

data CheckT : (gndn : Ctx n m) -> (dtys : Vect m (Ty (getKind gndn))) -> Ty (getKind gndn) -> Term gndn -> Type where
  YesT : (gtys : SnocVect n (Ty (getKind gndn))) -> (t : Term gndn (gtys, Yes tya, dtys) val) -> CheckT gndn dtys tya val

data SynthM : (gndn : Ctx n m) -> (dtys : Vect m (Ty (getKind gndn))) -> Match gndn -> Type where
  YesM : (gtys : SnocVect n (Ty (getKind gndn))) -> (ty : Ty (getKind gndn)) -> (m : Match gndn (gtys, Yes ty, dtys) match) -> SynthM gndn dtys match

data CheckC : (gndn : Ctx n m) -> (dtys : Vect m (Ty (getKind gndn))) -> Cmd gndn -> Type where
  YesC : (gtys : SnocVect n (Ty (getKind gndn))) -> (c : Cmd gndn (gtys, No, dtys) cmd) -> CheckC gndn dtys cmd

mutual
  checkCmd : (gndn : Ctx n m) -> (dtys : Vect m (Ty (getKind gndn)))
          -> (cmd : Cmd gndn) -> Either String (CheckC gndn dtys cmd)
  checkCmd (g, (k, d)) dtys (C t m cov) = do
    YesM gtys1 ty m' <- synthMatch (g, k, d) dtys m
    YesT gtys2 t' <- checkTerm (g, k, d) dtys ty t
    pure (YesC (gtys2 ++ gtys1) (C ?covn ?covty ?t'' ?m')) -- <- needs sync between gtys

  checkTerm :  (gndn : Ctx n m) -> (dtys : Vect m (Ty (getKind gndn)))
          -> (ty : Ty (getKind gndn)) -> (trm : Term gndn) -> Either String (CheckT gndn dtys ty trm)
  checkTerm (g, (k, d)) dtys ty (Val x) = ?checkTerm_rhs_0
  checkTerm (g, (k, d)) dtys ty (Mu s cmd) = do
    (YesC gtys cmd') <- checkCmd (g, k, (s, k)::d) (ty :: dtys) cmd
    pure (YesT gtys $ Mu s cmd')

  checkValue :  (gndn : Ctx n m) -> (dtys : Vect m (Ty (getKind gndn)))
          -> (ty : Ty (getKind gndn)) -> (val : Value gndn) -> Either String (CheckV gndn dtys ty val)
  checkValue (g, (k, d)) dtys ty (Pair x y) = ?checkValue_rhs_0
  checkValue (g, (k, d)) dtys ty (Inl x) = ?checkValue_rhs_1
  checkValue (g, (k, d)) dtys ty (Inr x) = do
    (YesV gtys x') <- checkValue (g, k, d) dtys ty x
    pure (YesV gtys $ Inr x')
  checkValue (g, (k, d)) dtys ty Triv          = ?checkValue_rhs_3
  checkValue (g, (k, d)) dtys ty (Neg x y)     = ?checkValue_rhs_4
  checkValue (g, (k, d)) dtys ty (Down x y)    = ?checkValue_rhs_5
  checkValue (g, (Set, d)) dtys ty (Lam l r x) = ?checkValue_rhs_6

  synthMatch : (gndn : Ctx n m) -> (dtys : Vect m (Ty (getKind gndn)))
          -> (match : Match gndn) -> Either String (SynthM gndn dtys match)
  synthMatch (g, (k, d)) dtys (Mut s cmd) = do
    (YesC (gtys :< (ty)) cmd') <- checkCmd (g :< (s, k), k, d) dtys cmd
    pure (YesM gtys ty (Mut s cmd'))
  synthMatch (g, (k, d)) dtys (MatP sa sb x) = ?synthMatch_rhs_1
  synthMatch (g, (k, d)) dtys (MatS sa sb x y) = ?synthMatch_rhs_2
  synthMatch (g, (k, d)) dtys (MatNeg x s y) = ?synthMatch_rhs_3
  synthMatch (g, (k, d)) dtys (MatDown x s y) = ?synthMatch_rhs_4
  synthMatch (g, (Set, d)) dtys (AppC x y) = ?synthMatch_rhs_5
