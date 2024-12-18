module Simple.Polarised.MergedLinear 

import Ctxs.Run 
import Simple.Polarised.Ty 

-- TODO: Add Sublists to C
mutual 
  public export
  data Cmd : (k : Kind) -> Ctx -> Ctx -> Type where 
    C   : {a : Ty k} -> Term k g a d -> Match k g a d -> Cmd k g d

  public export
  data Term : (k : Kind) -> Ctx -> Ty k -> Ctx -> Type where
    Val  : Value k g a d -> Term k g a d
    MuP  : Cmd Set g (a::d) -> Term Set g a d
    MuN  : Cmd Op (a::g) d  -> Term Op g a d

  public export
  data Value : (k : Kind) -> Ctx -> Ty k -> Ctx -> Type where    
    VarP'  : Elem Set a g -> Value Set g a []
    VarN'  : Elem Op  a d -> Value Op  [] a d
    
    Pair  : {a, b : Ty k} -> Value k g a d -> Value k g b d -> Value k g (Mult a b) d
    Inl   : {x, y : Ty k} -> Value k g x d -> Value k g (Add x y) d
    Inr   : {x, y : Ty k} -> Value k g y d -> Value k g (Add x y) d
    Init  : Value k g One d

    NotNR : {e : Ty Op}  -> Value Op g e d -> Value Set g (NotN e) d
    DownR : {e : Ty Op}  -> Match Op g e d -> Value Set g (Down e) d 
    NotPL : {e : Ty Set} -> Value Set g e d -> Value Op g (NotP e) d
    UpL   : {e : Ty Set} -> Match Set g e d -> Value Op g (Up e) d

  public export
  data Match : (k : Kind) -> Ctx -> Ty k -> Ctx -> Type where
    CoVarP  : Elem Set a d -> Match Set g a d
    CoVarN  : Elem Op  a g -> Match Op g a d

    EmptyP : Match Set g a d
    EmptyN  : Match Op g a d 

    MutP   : Cmd Set (a::g) d -> Match Set g a d
    MutN    : {a : Ty Op}     -> Cmd Op g (a::d) -> Match Op g a d

    MatchSum  : {x, y : Ty Set} -> Cmd Set (x::g) d -> Cmd Set (y::g) d -> Match Set g (Sum x y) d 
    MatchWith : {a, b : Ty Op}  -> Cmd Op g (a::d)  -> Cmd Op g (b::d)  -> Match Op g (With a b) d

    MatchPair : {x, y : Ty Set} -> Cmd Set (x::y::g) d -> Match Set g (Ten x y) d
    MatchPara : {a, b : Ty Op}  -> Cmd Op g (a::b::d) -> Match Op g (Par a b) d

    MatNegL : {a : Ty Op} -> Cmd Set g (a::d) -> Match Set g (NotN a) d 
    MatNegR : {a : Ty Set} -> Cmd Op (a::g) d -> Match Op g (NotP a) d 

    MatDown : {a : Ty Op} -> Cmd Set (a::g) d -> Match Set g (Down a) d
    MatUp : {a : Ty Set} -> Cmd Op g (a::d) -> Match Op g (Up a) d

--posId' : {a : Ty Set} -> Cmd Set [a] [a]
--posId' = C (Val $ VarP Here) (CoVarP Here)
