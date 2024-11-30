import Polymorphic.CBV.Term

import Ctxs.Thin 
import Ctxs.Thin2 
import Polymorphic.Ty
import Polymorphic.Ctx
import Data.List.Elem 
import Polymorphic.CBV.Scoped 

Ctx : Names -> List (Ty g s) -> Type  

mutual
  public export
  data CheckCmd : (ks : List Kind) -> (gs, ds : Names) -> Cmd ks gs ds -> Type where
--    YesCmd : (g : Ctx gs gtys) -> (d : Ctx ds dtys) -> (c : Cmd ks gs ds) -> DerivCmd ks g d c -> CheckCmd ks gs ds c 
--    NoCmd : {c : Cmd g d} -> CheckCmd g d c

  data CheckT : (ks : List Kind) -> (gs, ds : Names) -> Term ks gs ds -> (k: Kind) -> Ty ks k -> Type where
--    OkT  : (g : Ctx gs gtys) -> (d : Ctx ds dtys) -> (t : Term gs ds) -> DerivTerm g d t n ty -> CheckT gs ds t n ty
--    BadT : {t : Term g d} -> CheckT g d t n ty

  public export
  data CheckV : (ks : List Kind) -> (gs, ds : Names) -> Value ks gs ds -> (k: Kind) -> Ty ks k-> Type where
--    OkV  : (g : Ctx gs gtys) -> (d : Ctx ds dtys) -> (v : Value gs ds) -> DerivValue g d v n ty -> CheckV gs ds v n ty
--    BadV : {t : Value g d} -> CheckV g d t n ty

  public export
  data SynthC : (ks : List Kind) -> (gs, ds : Names) -> CoTerm ks gs ds -> Type where 
--    YesC : (g : Ctx gs gtys) -> (d : Ctx ds dtys) -> (c : CoTerm gs ds) 
--        -> (n : Nat ** ty ** DerivCoTerm g d c n ty) -> SynthC gs ds c 
--    NoC : {c : CoTerm g d} -> SynthC g d c 
