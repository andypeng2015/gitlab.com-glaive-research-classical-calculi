import ExpSubst.Polymorphic.Polar.Derivation as Deriv

import ExpSubst.Polymorphic.Polar.Ty
import ExpSubst.Polymorphic.Polar.Kind
import ExpSubst.Polymorphic.Polar.Ctx
import Data.List.Elem
import Ctxs.Ctx1
import Ctxs.MaybeQuantifiers
import Data.List.Quantifiers
import ExpSubst.Polymorphic.Polar.Scoped as Scoped
import Data.Vect

%name Scoped.Term t, t1, t2, t3

data CheckT : (k : Kind) -> (g : Ctx1 a) -> (d : Ctx1 b) -> Term g k d -> Ty a k b -> Type where
  OkT  : (mg : Map1 g gtys) -> (md : Map1 d dtys) -> (t : Term g k d) -> Deriv.Term k g d mg md t ty
        -> CheckT k g d t ty

public export
data CheckV : (k : Kind) -> (g : Ctx1 a) -> (d : Ctx1 b) -> Value g k d -> Ty a k b -> Type where
  OkV  : (mg : Map1 g gtys) -> (md : Map1 d dtys) -> (v : Value g k d)
      -> Deriv.Value k g d mg md v ty -> CheckV k g d v ty

public export
data CheckCmd : (k : Kind) -> (g : Ctx1 a) -> (d : Ctx1 b) -> Cmd k g d -> Type where
  YesCmd : {gtys : All (AllM Ty') as} -> {dtys : All (AllM Ty') bs}
      -> (mg : Map1 g gtys) -> (md : Map1 d dtys) -> Cmd k g d
      -> Deriv.Cmd k g d mg md c -> CheckCmd k g d c

public export
data SynthC : (k : Kind) -> (g : Ctx1 a) -> (d : Ctx1 b) -> Match g k d -> Type where
  YesC : (mg : Map1 g gtys) -> (md : Map1 d dtys) -> (mc : Match g k d)
      -> (Deriv.Match k g d mg md c ty) -> SynthC k g d m

{-
The relationship between `as` in `gtys` in Map1 and `a` in (g : Ctx1 a) needs to be explicit!
Oof...
 -}

mutual
  checkCmd : (k : Kind) -> {ls, rs : Ctx} -> {g : Ctx1 ls} -> {d : Ctx1 rs}
          -> (mg : Map1 g gtys) -> (md : Map1 d dtys) -> (c : Cmd k g d) -> Either String (CheckCmd k g d c)
  checkCmd k mg md (C t m) = ?c0_0
  checkCmd k mg md (Let x y) = ?c0_1

  checkTerm : (k : Kind) -> {ls, rs : Ctx} -> {g : Ctx1 ls} -> {d : Ctx1 rs}
          -> (mg : Map1 g gtys) -> (md : Map1 d dtys) -> (ty : Ty ls k rs) -> (t : Term g k d) -> Either String (CheckT k g d t ty)
  checkTerm k mg md ty (Val v) with (checkValue k mg md ty v)
    checkTerm k mg md ty (Val v) | (Left s) = Left s
    checkTerm k mg md ty (Val v) | (Right (OkV mg' md' v dv))
      = Right $ OkT mg' md' (Val v) (Val dv)

  checkTerm {ls, rs} k mg md ty (Mu {k} s cmd) with (checkCmd k mg (Cons s k ty md) cmd)
    checkTerm {ls, rs}  k mg md ty (Mu {k} s cmd) | (Left y) = Left y
    checkTerm {ls, rs}  k mg md ty (Mu {k} s cmd) | (Right (YesCmd mg' (Cons s k ty' md') cmd' dc)) =
      Right $ OkT mg' md' (Mu s cmd) (Mu ?dc') --(Mu s cmd') (Mu ?dc')
    checkTerm {ls, rs}  k mg md ty (Mu {k} s cmd) | (Right (YesCmd mg' (Skip (s, k) md') c z)) = Left $ "Oh no"

--    checkTerm mg md ty (Mu s cmd) | (Right (YesCmd mg' (Cons (s, k') lty md') cmd' dc)) =
--      Right $ OkT mg' md' (Mu s cmd) ?x0

  checkValue : (k : Kind) -> (mg : Map1 g gtys) -> (md : Map1 d dtys) -> (ty : Ty a k b) -> (v : Value g k d) -> Either String (CheckV k g d v ty)
  checkValue k mg md ty (Var x) = ?v000_0
  checkValue k mg md (NTen (tx :: ty :: Nil)) (Lam s v) with (checkValue k (Cons s k tx mg) md tx v)
    checkValue k mg md (NTen (tx :: ty :: Nil)) (Lam s v) | (Left x) = ?wx_14
    checkValue k mg md (NTen (tx :: ty :: Nil)) (Lam s v) | (Right (OkV x y v dv)) =
      ?wx_17
  checkValue k mg md _ (Lam s v) = Left "err" -- with (checkValue k mg md )
  checkValue k mg md (NTen (tx :: ty :: Nil)) (Pair x y) = ?v000_1
  checkValue k mg md _ (Pair x y) = Left $ "Type mismatch for tensor"
  checkValue k mg md (Variant [(sx, tx), (sy, ty)]) (Inl x) with (checkValue k mg md tx x)
    checkValue k mg md (Variant [(sx, tx), (sy, ty)]) (Inl x) | (Left y) = Left y
    checkValue k mg md (Variant [(sx, tx), (sy, ty)]) (Inl x) | (Right (OkV mg' md' x dv)) =
      Right $ OkV mg' md' (Inl x) (Inl dv)
  checkValue k mg md (Variant [(sx, tx), (sy, ty)]) (Inr y) with (checkValue k mg md ty y)
    checkValue k mg md (Variant [(sx, tx), (sy, ty)]) (Inr y) | (Left er) = Left er
    checkValue k mg md (Variant [(sx, tx), (sy, ty)]) (Inr y) | (Right (OkV mg' md' y dv)) =
      Right $ OkV mg' md' (Inr y) (Inr dv)
  checkValue k mg md _ (Inr x) = Left $ "Type mismatch for +"
  checkValue k mg md _ (Inl x) = Left $ "Type mismatch for +"
  checkValue k mg md One Triv = Right $ OkV mg md Triv Triv
  checkValue k mg md _ Triv = Left $ "Type mismatch for 1"
  checkValue k mg md ty (Neg x y) = ?v000_5
  checkValue k mg md ty (Down x y) = ?v000_6
  checkValue k mg md ty (Pack x y) = ?v000_7
  checkValue Set mg md (Mu s ty) (In x) = ?v000_8
  checkValue Op mg md (Nu s ty) (In x) = ?v00s0_8
  checkValue k mg md _ (In x) = Left $ "Type mismatch for In"

  synthCoTerm : (k : Kind) -> (mg : Map1 g gtys) -> (md : Map1 d dtys) -> (m : Match g k d) -> Either String (SynthC k g d m)
  synthCoTerm k mg md (CoVar x) = ?m000s_0s
  synthCoTerm k mg md (Mut {k} s cmd) with (checkCmd k (Skip (s, k) mg) md cmd)
    synthCoTerm k mg md (Mut s cmd) | (Left x) = ?wx_13
    synthCoTerm k mg md (Mut s cmd) | (Right (YesCmd mg' md' c z)) = ?wx_15


  synthCoTerm k mg md (MatP sa sb x) = ?m000_2
  synthCoTerm k mg md (MatS sa sb x y) = ?m000_3
  synthCoTerm k mg md (Unpack sf str x) = ?m000_4
  synthCoTerm k mg md (Out sf str x) = ?m000_5
  synthCoTerm k mg md (MatNeg x s y) = ?m000_6
  synthCoTerm k mg md (MatDown x s y) = ?m000_7
