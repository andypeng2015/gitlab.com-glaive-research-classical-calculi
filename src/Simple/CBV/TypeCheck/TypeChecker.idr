module Simple.CBV.TypeCheck.TypeChecker 

import Simple.CBV.TypeCheck.Derivation 
import Simple.CBV.ScopeCheck.Scoped
import Simple.CBV.Ty
import Simple.CBV.Parse.Raw
import Ctxs.Map 
import Decidable.Equality
import Data.List.Elem

public export
data CheckT : (gs, ds : Names) -> Term gs ds -> Ty -> Type where
  OkT  : (g : Ctx gs gtys) -> (d : Ctx ds dtys) -> (t : Term gs ds) -> DerivTerm g d t ty -> CheckT gs ds t ty
  BadT : {t : Term g d} -> CheckT g d t ty

public export
data CheckV : (gs, ds : Names) -> Value gs ds -> Ty -> Type where
  OkV  : (g : Ctx gs gtys) -> (d : Ctx ds dtys) -> (v : Value gs ds) -> DerivValue g d v ty -> CheckV gs ds v ty
  BadV : {t : Value g d} -> CheckV g d t ty

public export
data CheckCmd : (gs, ds : Names) -> Cmd gs ds -> Type where
  YesCmd : (g : Ctx gs gtys) -> (d : Ctx ds dtys) -> (c : Cmd gs ds) -> DerivCmd g d c -> CheckCmd gs ds c 
  NoCmd : {c : Cmd g d} -> CheckCmd g d c

public export
data SynthC :  (gs, ds : Names) -> CoTerm gs ds -> Type where 
  YesC : (g : Ctx gs gtys) -> (d : Ctx ds dtys) -> (c : CoTerm gs ds) 
      -> (ty ** DerivCoTerm g d c ty) -> SynthC gs ds c 
  NoC : {c : CoTerm g d} -> SynthC g d c 

mutual
  checkCmd : (gs : Names) -> (d : Ctx ds dtys) -> (c : Cmd gs ds) -> CheckCmd gs ds c 
  checkCmd g d (C t m) with (synthCoTerm g d m)
    checkCmd g d (C t m) | (YesC gm dm m (ty ** dco)) with (checkTerm g d ty t)
      checkCmd g d (C t m) | (YesC gm dm m (ty ** dco)) | (OkT gm' dm' t dtrm) with (decUnion gm' gm, decUnion dm' dm)
        checkCmd g d (C t m) | (YesC gm dm m (ty ** dco)) | (OkT gm' dm' t dtrm) | ((Just ((fst ** gm'' ** unig))), Just ((fst' ** dm'' ** unid))) 
          = YesCmd gm'' dm'' (C t m) (C unig unid dtrm dco)
        checkCmd g d (C t m) | (YesC gm dm m (ty ** dco)) | (OkT gm' dm' t dtrm) | (_, _) = NoCmd
      checkCmd g d (C t m) | (YesC gm dm m (ty ** dco)) | BadT = NoCmd   
    checkCmd g d (C t m) | NoC = NoCmd  

  checkTerm : (gs : Names) -> (d : Ctx ds dtys) -> (ty : Ty) -> (t : Term gs ds) -> CheckT gs ds t ty 
  checkTerm gs d ty (Val v) with (checkValue gs d ty v)
    checkTerm g d ty (Val v) | (OkV x y v dv) 
    = OkT x y (Val v) (Val dv) 
    checkTerm g d ty (Val v) | BadV = BadT  
  checkTerm g d ty (Mu s x) = ?who_1 

  checkValue : (gs : Names) -> (d : Ctx ds dtys) -> (ty : Ty) -> (v : Value gs ds) -> CheckV gs ds v ty 
  checkValue g d ty (Var s prf) = case (singleton {as=g} s ty prf) of 
    ((fst ** ctxg)) => OkV ctxg d (Var s prf) (Var prf (believe_me prf)) -- TODO: This is a hack!!  
  checkValue g d ty (Pair x y) = ?what_1 
  checkValue g d ty (Lam a b x) = ?what_2 
  checkValue g d ty (Inl x) = ?what_3 
  checkValue g d ty (Inr x) = ?what_4 
  checkValue g d ty (FixV a x) = ?what_5 
  checkValue g d One Triv = ?what_6 
  checkValue g d ty Triv = BadV

  synthCoTerm : (gs : Names) -> (d : Ctx ds dtys) -> (c : CoTerm gs ds) -> SynthC gs ds c 
  synthCoTerm g d (CoVar s prf) = case find d prf of 
    ((Nothing ** snd)) => NoC 
    ((Just x) ** snd) => YesC (newMap.snd) d (CoVar s prf) (x ** CoVar snd prf)
  synthCoTerm g d Empty = ?when_1 
  synthCoTerm g d (Mut s x) = ?when_2 
  synthCoTerm g d (MatP l r cmd) with (checkCmd (l::r::g) d cmd)
    synthCoTerm g d (MatP l r cmd') | (YesCmd (Cons l (Just lty) (Cons r (Just rty) g')) d' cmd' dcmd) 
      = YesC g' d' (MatP l r cmd') (Ten lty rty ** MatP dcmd)
    synthCoTerm g d (MatP l r cmd') | (YesCmd (Cons l lty (Cons r rty g')) d' cmd' dcmd) 
      = ?oooops -- this needs to have fromMaybe to allow for the Top type
    synthCoTerm g d (MatP l r x) | NoCmd = NoC 
  synthCoTerm g d (MatS l r cl cr) with (checkCmd (l::g) d cl, checkCmd (r::g) d cr) 
    synthCoTerm g d (MatS l r x y) | ((YesCmd (Cons l tyl gm) dm x v), (YesCmd (Cons r tyr gm') dm' y v')) with (decUnion gm gm', decUnion dm dm')
          synthCoTerm g d (MatS l r x y) | ((YesCmd (Cons l (Just tyl) gm) dm x dc1), (YesCmd (Cons r (Just tyr) gm') dm' y dc2)) | ((Just ((fst ** gm'' ** unig))), Just ((fst' ** dm'' ** unid))) 
            = YesC gm'' dm'' (MatS l r x y) (Sum tyl tyr ** MatS unig unid dc1 dc2)
          synthCoTerm g d (MatS l r x y) | ((YesCmd (Cons l tyl gm) dm x v), (YesCmd (Cons r tyr gm') dm' y v')) | (_, _) = ?what_0
    synthCoTerm g d (MatS l r x y) | (_, _) = NoC  
  synthCoTerm g d (AppC x y) = ?when_5 


run : Cmd -> {ds : Names} -> (gs : Names) -> (d : Ctx ds dtys) -> Maybe (c : Cmd gs ds ** CheckCmd gs ds c)
run cmd gs d = case Scoped.checkCmd cmd gs ds of 
  Nothing => Nothing
  (Just c') => let x = TypeChecker.checkCmd gs d c' in 
    Just $ (c' ** x)  


runex = run chkMerge ["sum a b"] (Cons "c" (Just NAT) Nil)