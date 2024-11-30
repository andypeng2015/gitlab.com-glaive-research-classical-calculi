module IsoRecursive.CBV.TypeCheck.TypeChecker 

import IsoRecursive.CBV.TypeCheck.Derivation 
import IsoRecursive.CBV.ScopeCheck.Scoped
import IsoRecursive.CBV.Ty
import IsoRecursive.CBV.Parse.Raw
import IsoRecursive.CBV.Ctx

import Ctxs.Map 
import Decidable.Equality
import Data.List.Elem

public export
data CheckT : (gs, ds : Names) -> Term gs ds -> (n: Nat) -> Ty n -> Type where
  OkT  : (g : Ctx gs gtys) -> (d : Ctx ds dtys) -> (t : Term gs ds) -> DerivTerm g d t n ty -> CheckT gs ds t n ty
  BadT : {t : Term g d} -> CheckT g d t n ty

public export
data CheckV : (gs, ds : Names) -> Value gs ds -> (n : Nat) -> Ty n-> Type where
  OkV  : (g : Ctx gs gtys) -> (d : Ctx ds dtys) -> (v : Value gs ds) -> DerivValue g d v n ty -> CheckV gs ds v n ty
  BadV : {t : Value g d} -> CheckV g d t n ty

public export
data CheckCmd : (gs, ds : Names) -> Cmd gs ds -> Type where
  YesCmd : (g : Ctx gs gtys) -> (d : Ctx ds dtys) -> (c : Cmd gs ds) -> DerivCmd g d c -> CheckCmd gs ds c 
  NoCmd : {c : Cmd g d} -> CheckCmd g d c

public export
data SynthC :  (gs, ds : Names) -> CoTerm gs ds -> Type where 
  YesC : (g : Ctx gs gtys) -> (d : Ctx ds dtys) -> (c : CoTerm gs ds) 
      -> (n : Nat ** ty ** DerivCoTerm g d c n ty) -> SynthC gs ds c 
  NoC : {c : CoTerm g d} -> SynthC g d c 

mutual
  checkCmd : (gs : Names) -> (d : Ctx ds dtys) -> (c : Cmd gs ds) -> CheckCmd gs ds c 
  checkCmd g d (C t m) with (synthCoTerm g d m)
    checkCmd g d (C t m) | (YesC gm dm m (n' ** ty ** dco)) with (checkTerm g d n' ty t)
      checkCmd g d (C t m) | (YesC gm dm m (n' ** ty ** dco)) | (OkT gm' dm' t dtrm) with (decUnion gm' gm, decUnion dm' dm)
        checkCmd g d (C t m) | (YesC gm dm m (n' ** ty ** dco)) | (OkT gm' dm' t dtrm) | ((Just ((fst ** gm'' ** unig))), Just ((fst' ** dm'' ** unid))) 
          = YesCmd gm'' dm'' (C t m) (C unig unid dtrm dco)
        checkCmd g d (C t m) | (YesC gm dm m (n' ** ty ** dco)) | (OkT gm' dm' t dtrm) | (_, _) = NoCmd
      checkCmd g d (C t m) | (YesC gm dm m (n' ** ty ** dco)) | BadT = NoCmd   
    checkCmd g d (C t m) | NoC = NoCmd  

  checkTerm : (gs : Names) -> (d : Ctx ds dtys) -> (n : Nat) -> (ty : Ty n) -> (t : Term gs ds) -> CheckT gs ds t n ty 
  checkTerm gs d n ty (Val v) with (checkValue gs d n ty v)
    checkTerm g d n ty (Val v) | (OkV x y v dv) 
    = OkT x y (Val v) (Val dv) 
    checkTerm g d ty n (Val v) | BadV = BadT  
  checkTerm g d ty n (Mu s x) = ?who_1 

  checkValue : (gs : Names) -> (d : Ctx ds dtys) -> (n : Nat) -> (ty : Ty n) -> (v : Value gs ds) -> CheckV gs ds v n ty 
  checkValue g d n ty (Var s prf) = case (singleton {as=g} s (E ty) prf) of 
    ((fst ** ctxg)) => OkV ctxg d (Var s prf) (Var prf (believe_me prf)) -- TODO: This is a hack!!  
  checkValue g d n ty (Pair x y) = ?what_1 
  checkValue g d n ty (Lam a b x) = ?what_2 
  checkValue g d n ty (Inl x) = ?what_3 
  checkValue g d n ty (Inr x) = ?what_4 
  checkValue g d n ty (FixV a x) = ?what_5 
  checkValue g d n One Triv = ?what_6 
  checkValue g d n ty Triv = BadV
  checkValue g d n (Fix ty) (In v) with (checkValue g d n (subst1t ty (Fix ty)) v)
    checkValue g d n (Fix ty) (In v) | (OkV g' d' v dv) = OkV g' d' (In v) (In dv) 
    checkValue g d n (Fix ty) (In v) | BadV = BadV  
  checkValue g d n _ (In v) = BadV
  checkValue g d n ty Triv = BadV
  
  synthCoTerm : (gs : Names) -> (d : Ctx ds dtys) -> (c : CoTerm gs ds) -> SynthC gs ds c 
  synthCoTerm g d (CoVar s prf) = case find d prf of 
    ((Nothing ** snd)) => NoC 
    ((Just (E {n} x)) ** snd) => YesC (newMap.snd) d (CoVar s prf) (n ** x ** CoVar snd prf)
  synthCoTerm g d Empty     = ?when_1 
  synthCoTerm g d (Mut s x) = ?when_2 
  synthCoTerm g d (MatP l r cmd) with (checkCmd (l::r::g) d cmd)
    synthCoTerm g d (MatP l r cmd') | (YesCmd (Cons l (Just (E {n=n1} lty)) (Cons r (Just (E {n=n2} rty)) g')) d' cmd' dcmd) 
      = YesC g' d' (MatP l r cmd') (n1+n2 ** Ten ?lty' ?rty' ** MatP ?dcmd') -- needs to unify these
    synthCoTerm g d (MatP l r cmd') | (YesCmd (Cons l lty (Cons r rty g')) d' cmd' dcmd) 
      = ?oooops -- this needs to have fromMaybe to allow for the Top type
    synthCoTerm g d (MatP l r x) | NoCmd = NoC 
  synthCoTerm g d (MatS l r cl cr) with (checkCmd (l::g) d cl, checkCmd (r::g) d cr) 
    synthCoTerm g d (MatS l r x y) | ((YesCmd (Cons l tyl gm) dm x v), (YesCmd (Cons r tyr gm') dm' y v')) with (decUnion gm gm', decUnion dm dm')
          synthCoTerm g d (MatS l r x y) | ((YesCmd (Cons l (Just (E tyl)) gm) dm x dc1), (YesCmd (Cons r (Just (E tyr)) gm') dm' y dc2)) | ((Just ((fst ** gm'' ** unig))), Just ((fst' ** dm'' ** unid))) 
            = YesC gm'' dm'' (MatS l r x y) (?ns ** Sum ?tyl' ?tyr'' ** MatS unig unid ?dc1'' ?dc2')
          synthCoTerm g d (MatS l r x y) | ((YesCmd (Cons l tyl gm) dm x v), (YesCmd (Cons r tyr gm') dm' y v')) | (_, _) = ?what_0
    synthCoTerm g d (MatS l r x y) | (_, _) = NoC  
  synthCoTerm g d (AppC x y) = ?when_5 
  synthCoTerm g d (Out co) with (synthCoTerm g d co)
    synthCoTerm g d (Out co) | (YesC x y co ((fst ** snd))) 
      = ?wher_2
    synthCoTerm g d (Out co) | NoC = ?wher_1
--  synthCoTerm g d (Out v {n} ty cmd) with (checkCmd (v::g) d cmd)
--    synthCoTerm g d (Out v {n} ty cmd) | (YesCmd (Cons v (Just (E  ty')) g') d' cmd dcmd) 
--      = YesC g' d' (Out v {n} ty cmd) (n ** Fix ty' ** Out ?ty' dcmd)
--    synthCoTerm g d (Out v {n} ty cmd) | (YesCmd (Cons v j g') d' cmd dcmd) = NoC -- if it's nothing or wrong scope
--    synthCoTerm g d (Out v {n} ty cmd) | NoCmd = NoC


run : Cmd -> {ds : Names} -> (gs : Names) -> (d : Ctx ds dtys) -> Maybe (c : Cmd gs ds ** CheckCmd gs ds c)
run cmd gs d = case Scoped.checkCmd cmd gs ds of 
  Nothing => Nothing
  (Just c') => let x = TypeChecker.checkCmd gs d c' in 
    Just $ (c' ** x)  


--runex = run chkMerge ["sum a b"] (Cons "c" (Just NAT) Nil)