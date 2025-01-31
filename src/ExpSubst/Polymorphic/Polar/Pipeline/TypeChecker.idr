import ExpSubst.Polymorphic.Polar.Derivation as Deriv

import ExpSubst.Polymorphic.Polar.Ty
import ExpSubst.Polymorphic.Polar.Kind
import ExpSubst.Polymorphic.Polar.Ctx
import Data.List.Elem
import Ctxs.Ctx1
import Ctxs.MaybeQuantifiers
import Data.List.Quantifiers
import ExpSubst.Polymorphic.Polar.Scoped as Scoped

data CheckT : (g : Ctx1 a) -> (d : Ctx1 b) -> Term g k d -> Ty a k b -> Type where
  OkT  : (mg : Map1 g gtys) -> (md : Map1 d dtys) -> (t : Term g k d) -> Deriv.Term g d mg md t ty
        -> CheckT g d t ty
  BadT : {t : Term g k d} -> CheckT g d t ty

public export
data CheckV : (g : Ctx1 a) -> (d : Ctx1 b) -> Value g k d -> Ty a k b -> Type where
  OkV  : (mg : Map1 g gtys) -> (md : Map1 d dtys) -> (v : Value g k d) -> Deriv.Value g d mg md t ty
        -> CheckV g d v ty
  BadV : {t : Value g k d} -> CheckV g d t ty

public export
data CheckCmd : (g : Ctx1 a) -> (d : Ctx1 b) -> Cmd k g d -> Type where
  YesCmd : (mg : Map1 g gtys) -> (md : Map1 d dtys) -> Cmd k g d -> Deriv.Cmd g d mg md c -> CheckCmd g d c
  NoCmd : {c : Cmd k g d} -> CheckCmd g d c

public export
data SynthC : (g : Ctx1 a) -> (d : Ctx1 b) -> Match g k d -> Type where
  YesC : (mg : Map1 g gtys) -> (md : Map1 d dtys) -> (mc : Match g k d)
      -> (Deriv.Match g d mg md c ty) -> SynthC gs ds m
  NoC : {c : Match g k d} -> SynthC g d c


mutual
  checkCmd : (gs : Names) -> (d : Ctx ds dtys) -> (c : Cmd gs ds) -> CheckCmd gs ds c

  checkTerm : (gs : Names) -> (d : Ctx ds dtys) -> (n : Nat) -> (ty : Ty n) -> (t : Term gs ds) -> CheckT gs ds t n ty

  checkValue : (gs : Names) -> (d : Ctx ds dtys) -> (n : Nat) -> (ty : Ty n) -> (v : Value gs ds) -> CheckV gs ds v n ty

  synthCoTerm : (gs : Names) -> (d : Ctx ds dtys) -> (c : CoTerm gs ds) -> SynthC gs ds c
