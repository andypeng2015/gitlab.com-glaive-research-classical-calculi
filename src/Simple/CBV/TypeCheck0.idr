import Simple.CBV.Ty
import Simple.CBV.Scoped
import Simple.CBV.Derivation0
import Ctxs.Map
import Data.List.Elem

-- Version with maps - fully broken?
public export
data CheckT : (gs, ds : Names) -> Term gs ds -> Ty -> Type where
  YesT  : (g : Ctx gs gtys) -> (d : Ctx ds dtys) -> (t : Term gs ds) -> DerivTerm g d t ty -> CheckT gs ds t ty

public export
data CheckV : (gs, ds : Names) -> Value gs ds -> Ty -> Type where
  YesV  : (g : Ctx gs gtys) -> (d : Ctx ds dtys) -> (v : Value gs ds) -> DerivValue g d v ty -> CheckV gs ds v ty

public export
data CheckCmd : (gs, ds : Names) -> Cmd gs ds -> Type where
  YesCmd : (g : Ctx gs gtys) -> (d : Ctx ds dtys) -> (c : Cmd gs ds) -> DerivCmd g d c -> CheckCmd gs ds c

public export
data SynthC :  (gs, ds : Names) -> CoTerm gs ds -> Type where
  YesC : (g : Ctx gs gtys) -> (d : Ctx ds dtys) -> (c : CoTerm gs ds)
      -> (ty ** DerivCoTerm g d c ty) -> SynthC gs ds c

mutual
  checkCmd : (gs : Names) -> (d : Ctx ds dtys) -> (c : Cmd gs ds) -> Either String (CheckCmd gs ds c)


  checkTerm : (gs : Names) -> (d : Ctx ds dtys) -> (ty : Ty) -> (t : Term gs ds) -> Either String (CheckT gs ds t ty)
  checkTerm gs d ty (Val x) = ?x00_0
  checkTerm gs d ty (Mu s cmd) with (checkCmd gs (Cons s (Just ty) d) cmd)
      checkTerm gs d ty (Mu s cmd) | (Left y) = Left y
      checkTerm gs d ty (Mu s cmd) | (Right (YesCmd g' (Cons s Nothing d') cmd dcmd)) = Left "Typecheck error"
      checkTerm gs d ty (Mu s cmd) | (Right (YesCmd g' (Cons s (Just ty') d') cmd dcmd))
        = Right $ YesT g' d' (Mu s cmd) (Mu dcmd)

  checkValue : (gs : Names) -> (d : Ctx ds dtys) -> (ty : Ty) -> (v : Value gs ds) -> Either String (CheckV gs ds v ty)

  synthCoTerm : (gs : Names) -> (d : Ctx ds dtys) -> (c : CoTerm gs ds) -> Either String (SynthC gs ds c)
  synthCoTerm gs d (CoVar s x) = ?cssas_0
  synthCoTerm gs d Empty = ?cssas_1
  synthCoTerm gs d (Mut s cmd) with (checkCmd (s::gs) d cmd)
    synthCoTerm g d (Mut s cmd) | (Right $ YesCmd (Cons s (Just rty) g') d' cmd dcmd)
      = Right $ YesC g' d' (Mut s cmd) (rty ** Mut dcmd)
    synthCoTerm g d (Mut s cmd) | (Right $ YesCmd (Cons s Nothing g') y cmd z) = Left "type-check fail"
    synthCoTerm g d (Mut s cmd) | Left e = Left e

  synthCoTerm gs d (MatP l r x) = ?cssas_3
  synthCoTerm gs d (MatS l r x y) = ?cssas_4
  synthCoTerm gs d (AppC x y) = ?cssas_5