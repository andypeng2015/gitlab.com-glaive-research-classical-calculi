import ExpSubst.Simple.Derivation

import ExpSubst.Simple.Scoped as Scoped
import Data.List.Quantifiers
import Data.SnocList.Quantifiers
import Ctxs.Foc
import Ctxs.FocQuant
import Decidable.Equality

data CheckV : (gndn : Ctx) -> (ty : AllFoc Ty gndn.foc) -> (dtys : All Scope gndn.ctxd) -> Value gndn -> Type where
  YesV : (gtys : All Scope gn) -> (v : Value (C gn (Yes k) dn) (gtys, Yes tya, dtys) val) -> CheckV (C gn (Yes k) dn) (Yes tya) dtys val

data CheckT : (gndn : Ctx) -> (ty : AllFoc Ty gndn.foc) -> (dtys : All Scope gndn.ctxd) -> Term gndn -> Type where
  YesT : (gtys : All Scope gn) -> (v : Term (C gn (Yes k) dn) (gtys, Yes tya, dtys) term) -> CheckT (C gn (Yes k) dn) (Yes tya) dtys term

data SynthM : (gndn : Ctx) -> (dtys : All Scope gndn.ctxd) -> Match gndn -> Type where
  YesM : (gtys : All Scope gn) -> (ty : Ty k) -> (v : Match (C gn (Yes k) dn) (gtys, Yes ty, dtys) match) -> SynthM (C gn (Yes k) dn) dtys match

data CheckC : (gndn : Ctx) -> (dtys : All Scope gndn.ctxd) -> Cmd gndn -> Type where
  YesC : (gtys : All Scope gn) -> (v : Cmd (C gn No dn) (gtys, No, dtys) cmd)  -> CheckC (C gn No dn) dtys cmd

mutual
  checkCmd : (gndn : Ctx) -> (dtys : All Scope gndn.ctxd)
          -> (cmd : Cmd gndn) -> Either String (CheckC gndn dtys cmd)
  checkCmd (C g No d) dtys (Cut c1 c2 t m) = do ?x_0

  checkTerm :  (gndn : Ctx) -> (ty : AllFoc Ty gndn.foc) -> (dtys : All Scope gndn.ctxd)
          -> (trm : Term gndn) -> Either String (CheckT gndn ty dtys trm)
  checkTerm (C g (Yes k) d) (Yes ty) dtys (Val v) = do
    (YesV gtys v') <- checkValue (C g (Yes k) d) (Yes ty) dtys v
    pure $ YesT gtys (Val v')
  checkTerm (C g (Yes k) d) (Yes ty) dtys (Mu s cmd) = do
    (YesC gtys cmd') <- checkCmd (C g No ((s, k) :: d)) (ty :: dtys) cmd
    pure (YesT gtys $ Mu s cmd')

  checkValue :  (gndn : Ctx) -> (ty : AllFoc Ty gndn.foc) -> (dtys : All Scope gndn.ctxd)
          -> (val : Value gndn) -> Either String (CheckV gndn ty dtys val)
  checkValue (C [< (s, k)] (Yes k) []) (Yes ty) [] Var = Right $ YesV [< ty] $ Var ty
  checkValue (C [<] (Yes k) []) (Yes One) [] Triv  = Right $ YesV [<] $ Triv
  checkValue (C [<] (Yes k) []) _ [] Triv  = Left "type error"
  checkValue (C g (Yes k) d) (Yes (Mult x y)) dtys (Pair c1 c2 l r) = ?checkValue_rhs_8
  checkValue (C g (Yes k) d) (Yes _) dtys (Pair c1 c2 l r) = Left "err"
  checkValue (C g (Yes k) d) (Yes (Add l r)) dtys (Inl x) = do
    (YesV gtys x') <- checkValue (C g (Yes k) d) (Yes l) dtys x
    pure (YesV gtys $ Inl x')
  checkValue (C g (Yes k) d) (Yes _) dtys (Inl x) = Left "err"
  checkValue (C g (Yes k) d) (Yes (Add l r)) dtys (Inr x) = do
    (YesV gtys x') <- checkValue (C g (Yes k) d) (Yes r) dtys x
    pure (YesV gtys $ Inr x')
  checkValue (C g (Yes k) d) (Yes _) dtys (Inr x) = Left "err"
  checkValue (C g (Yes k) d) (Yes (Not prf w)) dtys (Neg prfl v) with (prf)
    checkValue (C g (Yes Op) d) (Yes (Not L w)) dtys (Neg L v) | L = do
      (YesV gtys x') <- checkValue (C g (Yes Set) d) (Yes w) dtys v
      pure (YesV gtys $ Neg L x')
    checkValue (C g (Yes Set) d) (Yes (Not R w)) dtys (Neg R v) | R = do
      (YesV gtys x') <- checkValue (C g (Yes Op) d) (Yes w) dtys v
      pure (YesV gtys $ Neg R x')
  checkValue (C g (Yes k) d) (Yes _) dtys (Neg x y) = Left "err"
  checkValue (C g (Yes k) d) (Yes (Shift prf w)) dtys (Down prf' m) with (prf)
    checkValue (C g (Yes Op) d) (Yes (Shift L w)) dtys (Down L m) | L = do
      (YesM gtys ty' m') <- synthMatch (C g (Yes Set) d) dtys m
      case decEq w ty' of
        (No contra) => Left "err"
        (Yes Refl) => pure (YesV gtys $ Down L m')
    checkValue (C g (Yes Set) d) (Yes (Shift R w)) dtys (Down R m) | R = do
      (YesM gtys ty' m') <- synthMatch (C g (Yes Op) d) dtys m
      case decEq w ty' of
        (No contra) => Left "err"
        (Yes Refl) => pure (YesV gtys $ Down R m')
  checkValue (C g (Yes k) d) (Yes _) dtys (Down x y)  = Left "err"
  checkValue (C g (Yes Set) d) (Yes _) dtys (Lam l r x) = Left "err"
--  checkValue (C g (Yes Set) d) (Yes y) dtys (Lam l r x) = ?checkValue_rhs_10

  partial
  synthMatch : (gndn : Ctx) -> (dtys : All Scope gndn.ctxd)
          -> (match : Match gndn) -> Either String (SynthM gndn dtys match)
  synthMatch (C [<] (Yes k) [(s, k)]) [x] CoVar = Right $ YesM [<] x $ CoVar x
  synthMatch (C g (Yes k) d) dtys (Mut s cmd) = do
    (YesC (gtys :< ty) cmd') <- checkCmd (C (g :< (s, k)) No d) dtys cmd
    pure (YesM gtys ty (Mut s cmd'))
  synthMatch (C g (Yes k) d) dtys (MatP sa sb cmd) = do
    (YesC (gtys :< tya :< tyb) cmd') <- checkCmd (C (g :< (sa, k) :< (sb, k)) No d) dtys cmd
    pure (YesM gtys (Mult tya tyb) (MatP sa sb cmd'))
  synthMatch (C g (Yes k) d) dtys (MatS c1 c2 sa sb x y) = ?synthMatch_rhs_2
  synthMatch (C g (Yes k) d) dtys (MatNeg prf s y) with (prf)
    synthMatch (C g (Yes Op) d) dtys (MatNeg L s cmd) | L = do
      (YesC (gtys :< ty) cmd') <- checkCmd (C (g :< (s, Set)) No d) dtys cmd
      pure (YesM gtys (Not L ty) (MatNeg L s cmd'))
    synthMatch (C g (Yes Set) d) dtys (MatNeg R s cmd) | R = do
      (YesC (gtys :< ty) cmd') <- checkCmd (C (g :< (s, Op)) No d) dtys cmd
      pure (YesM gtys (Not R ty) (MatNeg R s cmd'))
  synthMatch (C g (Yes k) d) dtys (MatDown prf s ann cmd) with (prf)
    synthMatch (C g (Yes Op) d) dtys (MatDown L s ann cmd) | L = do
      (YesC gtys cmd') <- checkCmd (C g No ((s, Set) :: d)) (ann::dtys) cmd
      pure (YesM gtys (Shift L ann) (MatDown L s ann cmd'))
    synthMatch (C g (Yes Set) d) dtys (MatDown prf s ann cmd) | R = do
      (YesC gtys cmd') <- checkCmd (C g No ((s, Op) :: d)) (ann::dtys) cmd
      pure (YesM gtys (Shift R ann) (MatDown R s ann cmd'))
  synthMatch (C g (Yes Set) d) dtys (AppC c1 c2 x y) = ?synthMatch_rhs_5
