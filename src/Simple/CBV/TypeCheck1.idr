import Simple.CBV.Ty
import Simple.CBV.Scoped
import Simple.CBV.TermNamed
import Simple.CBV.Derivation
import Ctxs.Map
import Data.List.Elem

-- Version with a ton of green slime, mostly broken
-- for blog, explain that we start like this, and then split the two contexts like in TypeCheck2

forgetTys : List (String, Ty) -> List String
forgetTys [] = []
forgetTys (x :: xs) = fst x :: forgetTys xs

forgetElem : Elem (s, ty) g -> Elem s (forgetTys g)
forgetElem Here = Here
forgetElem (There x) = There $ forgetElem x

mutual
  forgetTyCmd : Cmd g d -> Cmd (forgetTys g) (forgetTys d)
  forgetTyCmd (C x y) = C (forgetTyTerm x) (forgetTyMatch y)

  forgetTyValue : Value g ty d -> Value (forgetTys g) (forgetTys d)
  forgetTyValue (Var {s} x) = Var s $ forgetElem x
  forgetTyValue (Pair x y) = ?forgetTyValue_rhs_1
  forgetTyValue (Inl x) = ?forgetTyValue_rhs_2
  forgetTyValue (Inr x) = ?forgetTyValue_rhs_3

  forgetTyTerm : Term g ty d -> Term (forgetTys g) (forgetTys d)
  forgetTyTerm (Val x) = Val $ forgetTyValue x
  forgetTyTerm (Mu s x) = Mu s $forgetTyCmd x

  forgetTyMatch : CoTerm g ty d -> CoTerm (forgetTys g) (forgetTys d)
  forgetTyMatch (CoVar x) = ?wx_0
  forgetTyMatch (Mut s x) = Mut s $ forgetTyCmd x

-- Version of type-checker that uses intrinsically-typed output

data CheckV : (g : Names) -> (d : NamedCtx) -> Ty -> Value g (forgetTys d) -> Type where
  YesV  : (t : Value g ty d) -> CheckV (forgetTys g) d ty (forgetTyValue t)

data CheckT : (g : Names) -> (d : NamedCtx) -> Ty ->  Term g (forgetTys d) -> Type where
  YesT  : (t : Term g ty d) -> CheckT (forgetTys g) d ty (forgetTyTerm t)

data SynthC : (g : Names) -> (d : NamedCtx) -> CoTerm g (forgetTys d) -> Type where
  YesM : (ty : Ty) -> (t : CoTerm g ty d) -> SynthC (forgetTys g) d (forgetTyMatch t)

data CheckCmd : (g : Names) -> (d : NamedCtx) -> Cmd g (forgetTys d) -> Type where
  YesC : {g, d : NamedCtx} -> (c : Cmd g d) -> CheckCmd (forgetTys g) d (forgetTyCmd c)


mutual
  checkCmd : (g : Names) -> (d : NamedCtx) -> (c : Cmd g (forgetTys d)) -> CheckCmd g d c
  checkCmd g d (C x y) = ?wh_0

  checkT : (g : Names) -> (d : NamedCtx) -> (ty : Ty) -> (t : Term g (forgetTys d)) -> CheckT g d ty t
  checkT g d ty (Val v) with (checkV g d ty v)
    checkT (forgetTys g) d ty (Val (forgetTyValue t)) | (YesV t) = YesT (Val t)
  checkT g d ty (Mu s cm) with (checkCmd g ((s, ty)::d) cm)
    checkT (forgetTys g) d ty (Mu s (forgetTyCmd cm)) | (YesC cm) = YesT (Mu s cm)

  checkV : (g : Names) -> (d : NamedCtx) -> (ty : Ty) -> (t : Value g (forgetTys d)) -> CheckV g d ty t

  checkCoTerm : (g : Names) -> (d : NamedCtx) -> (m : CoTerm g (forgetTys d)) -> SynthC g d m
  checkCoTerm g d (CoVar s x) = ?wxs_0
  checkCoTerm g d (Mut s cmd) with (checkCmd (s::g) d cmd)
    checkCoTerm g d (Mut s x) | l = ?Wx
  checkCoTerm g d (MatP l r x) = ?wxs_3
  checkCoTerm g d (MatS l r x y) = ?wxs_4
  checkCoTerm g d (AppC x y) = ?wxs_5
  checkCoTerm g d Empty = ?wxs_1
