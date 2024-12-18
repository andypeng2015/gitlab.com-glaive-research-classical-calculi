module Polymorphic.Polarised.Renaming

import Polymorphic.Polarised.Term 
import Polymorphic.Polarised.Ty
import Ctxs.Run 
import Ctxs.Ctx1
import Ctxs.Thin2KList 
import Ctxs.Thin 

mutual 
  rename : {t : Thin a' a} -> {t' : Op Thin b b'} 
        -> Thin2 g' t g -> Op Thin2 d t' d' -> Cmd a b g d -> Cmd a' b' g' d' 
  rename tg td (C x y) = ?w1_0 
  rename tg td (COp x y) = ?w1_1 

  renameTermP : {t : Thin a' a} -> {t' : Op Thin b b'} 
            -> Thin2 g' t g -> Op Thin2 d t' d' -> TermP a b g k d -> TermP a' b' g' k d' 
  renameTermP tg td (Val x) = ?w2_0 
  renameTermP tg td (Mu x)  = ?w2_1 

  renameTermN : {t : Thin a' a} -> {t' : Op Thin b b'} 
            -> Thin2 g' t g -> Op Thin2 d t' d' -> TermN a b g k d -> TermN a' b' g' k d' 
  renameTermN tg td (MutN x)    = ?w23_0 
  renameTermN tg td (MatR x y)  = ?w23_1 
  renameTermN tg td (MatPar x)  = ?w23_2 
  renameTermN tg td (MatNegR x) = ?w23_3 
  renameTermN tg td (MatUp x)   = ?w23_4 
  renameTermN tg td (RTLam x)   = ?w23_5 
  
  renameCoTermP : {t : Thin a' a} -> {t' : Op Thin b b'} 
            -> Thin2 g' t g -> Op Thin2 d t' d' -> CoTermP a b g k d -> CoTermP a' b' g' k d' 
  renameCoTermP tg td (Mut x)      = ?w24_0 
  renameCoTermP tg td (MatP x)     = ?w24_1 
  renameCoTermP tg td (MatS x y)   = ?w24_2 
  renameCoTermP tg td (MatNegL x)  = ?w24_3 
  renameCoTermP tg td (MatDown x)  = ?w24_4 
  renameCoTermP tg td (Unpack f x) = ?w24_5 
  renameCoTermP tg td (Out x)      = ?w24_6 

  renameCoTermN : {t : Thin a' a} -> {t' : Op Thin b b'} 
            -> Thin2 g' t g -> Op Thin2 d t' d' -> CoTermN a b g k d -> CoTermN a' b' g' k d' 
  renameCoTermN tg td (CoVal x) = ?w25_0 
  renameCoTermN tg td (MuN x)   = ?w25_1 

  renameValue : {t : Thin a' a} -> {t' : Op Thin b b'} 
            -> Thin2 g' t g -> Op Thin2 d t' d' -> Value a b g k d -> Value a' b' g' k d' 
  renameValue tg td (Pair x y) = ?w26_0
  renameValue tg td (Inl x)    = ?w26_1
  renameValue tg td (Inr x)    = ?w26_2
  renameValue tg td Triv       = ?w26_3
  renameValue tg td (NotNR x)  = ?w26_4
  renameValue tg td (DownR x)  = ?w26_5
  renameValue tg td (Pack x y) = ?w26_6

  renameStack : {t : Thin a' a} -> {t' : Op Thin b b'} 
            -> Thin2 g' t g -> Op Thin2 d t' d' -> Stack a b g k d -> Stack a' b' g' k d' 
  renameStack tg td Empty      = ?w27_0
  renameStack tg td (Fst x)    = ?w27_1
  renameStack tg td (Snd x)    = ?w27_2
  renameStack tg td (Para x y) = ?w27_3
  renameStack tg td (NotPL x)  = ?w27_4
  renameStack tg td (UpL x)    = ?w27_5
  renameStack tg td (TLam x y) = ?w27_6

