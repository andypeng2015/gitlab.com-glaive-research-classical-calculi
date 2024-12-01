import Polymorphic.CBV.Term

import Ctxs.Thin 
import Polymorphic.Ty
import Polymorphic.Ctx
import Data.List.Elem 
import Polymorphic.CBV.Scoped 
import Polymorphic.CBV.Derivation
import Ctxs.Map
import Decidable.Equality

mutual
  public export
  data CheckCmd : (ks : List Kind) -> (gs, ds : Names) -> Cmd ks gs ds -> Type where
    YesCmd : (g : Map gs gtys) -> (d : Map ds dtys) -> (c : Cmd ks gs ds) -> DerivCmd ks g d c -> CheckCmd ks gs ds c 
    NoCmd : {c : Cmd ks g d} -> CheckCmd ks g d c

  data CheckT : (ks : List Kind) -> (gs, ds : Names) -> Term ks gs ds -> (k: Kind) -> Ty ks k -> Type where
    OkT  : (g : Map gs gtys) -> (d : Map ds dtys) -> (t : Term ks gs ds) -> {ty : Ty ks k} -> DerivTerm ks g d t ty -> CheckT ks gs ds t k ty
    BadT : {t : Term ks g d} -> CheckT ks g d t ty k

  public export
  data CheckV : (ks : List Kind) -> (gs, ds : Names) -> Value ks gs ds -> (k: Kind) -> Ty ks k-> Type where
    OkV  : (g : Map gs gtys) -> (d : Map ds dtys) -> (v : Value ks gs ds) -> {ty : Ty ks k} -> DerivValue ks g d v ty -> CheckV ks gs ds v k ty
    BadV : {t : Value ks g d} -> CheckV ks g d t ty k

  public export
  data SynthC : (ks : List Kind) -> (gs, ds : Names) -> CoTerm ks gs ds -> Type where 
    YesC : (g : Map gs gtys) -> (d : Map ds dtys) -> (c : CoTerm ks gs ds) 
        -> (k : Kind ** ty : Ty ks k ** DerivCoTerm ks g d c ty) -> SynthC ks gs ds c 
        -- i think this needs to track the kinds in the output?
    NoC : {t : CoTerm ks g d} -> SynthC ks g d t

-- TODO: We need a Kind map for SynthC, since we need SynthC to return new kinds
--  data SynthC : (ks : List Kind) -> (gs, ds : Names) -> CoTerm ks gs ds -> Type where 
--    YesC : (g : Map gs gtys) -> (d : Map ds dtys) -> (c : CoTerm ks gs ds) -- ok This needs a Kind map
--        -> (k : Kind ** kinds : List Kind ** ty : Ty kinds k ** DerivCoTerm kinds g d c ty) -> SynthC ks gs ds c 

mutual
  checkCmd : (ks : List Kind) -> (gs : Names) -> (d : Map ds dtys) -> (c : Cmd ks gs ds) -> CheckCmd ks gs ds c 
  checkCmd ks g d (C t m) with (synthCoTerm ks g d m)
    checkCmd ks g d (C t m) | (YesC gm dm m (k ** ty ** dco)) with (checkTerm ks g d k ty t)
      checkCmd ks g d (C t m) | (YesC gm dm m (k ** ty ** dco)) | (OkT gm' dm' t dtrm) with (decUnion gm' gm, decUnion dm' dm)
        checkCmd ks g d (C t m) | (YesC gm dm m (k ** ty ** dco)) | (OkT gm' dm' t dtrm) | ((Just ((fst ** gm'' ** unig))), Just ((fst' ** dm'' ** unid))) 
          = YesCmd gm'' dm'' (C t m) (C ?dterm ?cterm) -- needs cover
        checkCmd ks g d (C t m) | (YesC gm dm m (k ** ty ** dco)) | (OkT gm' dm' t dtrm) | _ = NoCmd

      checkCmd ks g d (C t m) | (YesC gm dm m (k ** ty ** dco)) | BadT = NoCmd 
    checkCmd ks g d (C t m) | _ = NoCmd 


  checkTerm : (ks : List Kind) -> (gs : Names) -> (d : Map ds dtys) -> (k : Kind) -> (ty : Ty ks k) -> (t : Term ks gs ds) -> CheckT ks gs ds t k ty 
  checkTerm ks gs d k ty (Val x)  = ?whens_0 
  checkTerm ks gs d k ty (Mu a x) = ?whens_1 

  checkValue : (ks : List Kind) -> (gs : Names) -> (d : Map ds dtys) -> (k : Kind) -> (ty : Ty ks k) -> (v : Value ks gs ds) -> CheckV ks gs ds v k ty 
  checkValue ks gs d k ty (Var x) = ?when_0 
  checkValue ks gs d k' (Exists s f) (Pack {k} ty v) with (decEq s k)
    checkValue ks gs d k' (Exists s f) (Pack {k=s} ty v) | (Yes Refl) with (checkValue ks gs d k' (subst1t f ty) v)
      checkValue ks gs d k' (Exists s f) (Pack {k=s} ty v) | (Yes Refl) | OkV gm dm v dv 
        =  OkV gm dm (Pack ty v) (Pack dv)
      checkValue ks gs d k' (Exists s f) (Pack {k=s} ty v) | (Yes Refl) | BadV = BadV
    checkValue ks gs d k' (Exists s f) (Pack {k} ty v) | (No contra) = BadV  
  checkValue ks gs d k ty (Pack ty' x)          = BadV 

  checkValue ks gs d k ty (In x)                = ?when_2 
  checkValue ks gs d k ty (Pair x y)            = ?when_3 
  checkValue ks gs d k ty (Inl x)               = ?when_4 
  checkValue ks gs d k ty (Inr x)               = ?when_5 
  checkValue ks gs d k ty (Lam a b x)           = ?when_6 
  checkValue ks gs d k ty Triv = ?when_7 

  synthCoTerm : (ks : List Kind) -> (gs : Names) -> (d : Map ds dtys) -> (c : CoTerm ks gs ds) -> SynthC ks gs ds c 
  synthCoTerm ks gs d (Unpack k n cmd) with (checkCmd (k::ks) (n::gs) d cmd)
    synthCoTerm ks gs d (Unpack k n cmd) | (YesCmd (Cons n (Just (E {g} el)) gm) dm cmd dcmd) 
      = YesC gm dm (Unpack k n cmd) (k ** ?newty ** Unpack ?de)
    synthCoTerm ks gs d (Unpack k n x) | _ = ?whssst_1  
  synthCoTerm ks gs d (Out x)      = ?who_1 

  synthCoTerm ks gs d (CoVar x)    = ?who_2 
  synthCoTerm ks gs d Empty        = ?who_3 
  synthCoTerm ks gs d (Mut a x)    = ?who_4 
  synthCoTerm ks gs d (AppC x y)   = ?who_5 
  synthCoTerm ks gs d (MatP x y z) = ?who_6 