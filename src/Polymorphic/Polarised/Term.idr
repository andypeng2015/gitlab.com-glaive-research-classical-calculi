module Polymorphic.Polarised.Term 

import Polymorphic.Polarised.Ty
import Data.List.Elem 
import Ctxs.Ctx1

%hide Data.List1.infixr.(:::)

export infixr 8 :::

mutual
  public export
  data Cmd : (ls, rs : Ctx) -> Ctx1 ls -> Ctx1 rs -> Type where
    C   : TermP ls rs g Set d -> CoTermP ls rs g Set d -> Cmd ls rs g d
    COp : TermN ls rs g Op d  -> CoTermN ls rs g Op d -> Cmd ls rs g d

  public export
  data TermP   : (ls, rs : Ctx) -> Ctx1 ls -> Kind -> Ctx1 rs -> Type where 
    Val : Value ls rs g Set d      -> TermP ls rs g Set d 
    Mu  : Cmd   ls rs g (Set :: d) -> TermP ls rs g Set d

  public export
  data Value  : (ls, rs : Ctx) -> Ctx1 ls -> Kind -> Ctx1 rs -> Type where 
--    Var : Elem ks g a -> Value ks ns g a d
    Pair  : Value ls rs g Set d -> Value ls rs g Set d -> Value ls rs g Set d
    Inl   : Value ls rs g Set d -> Value ls rs g Set d
    Inr   : Value ls rs g Set d -> Value ls rs g Set d
    Triv  : Value ls rs g Set d
    NotNR : Stack ls rs g Op d  -> Value ls rs g Set d --(NotN e)
    DownR : TermN ls rs g Op d  -> Value ls rs g Set d --(Down e) 

    Pack  : (a : Ty ls Set rs) -> --{f : Ty (s :: ks) k} 
      Value ls rs g Set d -> Value ls rs g Set d
--    In   : (f : Ty (Set :: ks) Set) -> Value ks ls g (subst1t f (Fix f)) d -> Value ks ls g (Fix f) d

  public export
  data CoTermP : (ls, rs : Ctx) -> Ctx1 ls -> Kind -> Ctx1 rs -> Type where 
--    CoVar : Elem ks d a -> CoTerm ns ks g a d
    Mut     : Cmd ls rs (Set::g) d       -> CoTermP ls rs g Set d
    MatP    : Cmd ls rs (Set::Set::g) d  -> CoTermP ls rs g Set d
    MatS    : Cmd ls rs (Set::g) d       -> Cmd ls rs (Set::g) d -> CoTermP ls rs g Set d
    MatNegL : Cmd ls rs g (Op::d)        -> CoTermP ls rs g Set d -- (NotN a) 
    MatDown : Cmd ls rs (Op::g) d        -> CoTermP ls rs g Set d -- (Down a)
    Unpack  :  (f : Ty (Set :: as) s bs) -> Cmd (Set::as) bs (s :: Set ::: g) d -> CoTermP as bs g Set d 
    Out     : Cmd ls rs (?subst1t f (Fix f) :: g) d -> CoTermP ls rs g Set d -- (Fix f)

  public export
  data TermN   : (ls, rs : Ctx) -> Ctx1 ls -> Kind -> Ctx1 rs -> Type where 
--    CoVarN  : {a : Ty Op}     -> Elem Op a g -> TermN g a d
    MutN  : Cmd ls rs g (Op::d) -> TermN ls rs g Op d
    MatR  : Cmd ls rs g (Op::d) -> Cmd ls rs g (Op::d) -> TermN ls rs g Op d  

    MatPar  : Cmd ls rs g (Op::Op::d) -> TermN ls rs g Op d
    MatNegR : Cmd ls rs (Set::g) d    -> TermN ls rs g Op d
    MatUp   : Cmd ls rs g (Set::d)    -> TermN ls rs g Op d
    RTLam  : {f : Ty ls s (Op :: bs)} 
      -> Cmd ls (Op :: rs) g (s :: Op ::: d) -> TermN ls rs g Op d    

  public export
  data Stack  : (ls, rs : Ctx)  -> Ctx1 ls -> Kind -> Ctx1 rs -> Type where 
--    VarN   : Elem Op a d                -> Stack g a d
    Empty  : Stack ls rs g Op d
    Fst    : Stack ls rs g Op d   -> Stack ls rs g Op d 
    Snd    : Stack ls rs g Op d   -> Stack ls rs g Op d 
    Para   : Stack ls rs g Op d   -> Stack ls rs g Op d -> Stack ls rs g Op d
    NotPL : Value ls rs g Set d   -> Stack ls rs g Op d
    UpL   : CoTermP ls rs g Set d -> Stack ls rs g Op d
    TLam  : (a : Ty ls Op rs) -> --{f : Ty (s :: ks) k} 
      Stack ls rs g Op d  -> Stack ls rs g Op d
  
  public export
  data CoTermN : (ls, rs : Ctx)   -> Ctx1 ls -> Kind -> Ctx1 rs -> Type where 
    CoVal : Stack ls rs g Op d    -> CoTermN ls rs g Op d 
    MuN   : Cmd ls rs (Op :: g) d -> CoTermN ls rs g Op d


--merge : Cmd [] [] [Set] [Set] -> Cmd [] [] [Set] [Set] -> Cmd [] [] [Set] [Set]
--merge l r = ?xx --C (Val $ ?x) (MatS l r)
