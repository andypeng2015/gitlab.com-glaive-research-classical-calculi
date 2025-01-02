module Simple.CBV.Term

import Simple.CBV.Ty 

import Data.List.Elem
import Ctxs.SubList 

import Data.List.Quantifiers
import Data.List.Elem
import Ctxs.Relevant 

public export 
Ctx : Type 
Ctx = List Ty 

Swap : (ctx -> ty -> ctx -> Type) -> ctx -> ctx -> ty -> Type 
Swap p g d a = p g a d

mutual 
  public export
  data Cmd : Ctx -> Ctx -> Type where 
    C : {a : Ty} -> Term g a d -> CoTerm g a d -> Cmd g d

    Let : {a : Ty} -> Value g a d -> Cmd (a::g) d -> Cmd g d
    LetRec : {a : Ty} -> Value (a::g) a d -> Cmd (a::g) d -> Cmd g d

  public export
  data Term : Ctx -> Ty -> Ctx -> Type where
    Val  : Value g a d  -> Term g a d
    Mu   : Cmd g (a::d) -> Term g a d

  public export
  data Value : Ctx -> Ty -> Ctx -> Type where    
    Var  : Elem a g -> Value g a d
    Pairs : All (Swap Value g d) as -> Value g (NTen as) d
    Ins : {ty : Ty} -> Elem ty tys -> Value g ty d -> Value g (NSum tys) d
    Lam  : Cmd (a::g) (b::d) -> Value g (Imp a b) d
    FixV : Cmd (a::g) (a::d) -> Value g a d
    --    FixV : Cmd (a::g) (a::d) -> Value g a d

    Zero : Value g NAT d 
    Succ : Value g NAT d -> Value g NAT d 
    Nil : Value g LIST d
    Cons : Value g NAT d -> Value g LIST d -> Value g LIST d 

  public export
  data CoTerm : Ctx -> Ty -> Ctx -> Type where
    CoVar : Elem a d -> CoTerm g a d
    Empty : CoTerm g a d
    Mut   : Cmd (a::g) d -> CoTerm g a d
    MatchNPair : Cover tys g tysg -> Cmd tysg d -> CoTerm g (NTen tys) d 

    MatchCase : All (\ty => Cmd (ty::g) d) tys -> CoTerm g (NSum tys) d
    AppC  : Value g a d -> CoTerm g b d -> CoTerm g (Imp a b) d
    CaseList : Cmd g d
            -> Cmd (NAT :: LIST :: g) d
            -> CoTerm g LIST d


Init : Value g One d 
Init = Pairs []

idCovR : Cover [] g g

MatP  : Cmd (x::y::g) d -> CoTerm g (NTen [x, y]) d
MatP c = MatchNPair (Left $ Left idCovR) c 

UnitElim  : Cmd g d -> CoTerm g One d
UnitElim c = MatchNPair idCovR c 

ZeroElim : CoTerm g Zero d 
ZeroElim = MatchCase []

MatS  : Cmd (x::g) d -> Cmd (y::g) d -> CoTerm g (NSum [x, y]) d 
MatS left right = MatchCase [left, right]

-- Mut is the unary version of NSum - Huh. 
Mut'   : Cmd (a::g) d -> CoTerm g (NSum [a]) d
Mut' c = MatchCase [c]

shiftl : CoTerm g ty d -> CoTerm (x :: g) ty d
shiftr : Term g ty d   -> Term g ty (a :: d)

--fstl : {a, b : Ty} -> Term g (Ten a b) d -> Term g a d
--fstl t = Mu $ C (shiftr t) (MatP $ C (Val $ Var Here) (CoVar Here)) 
--
--outl : {a, b : Ty} -> CoTerm g (Sum a b) d -> CoTerm g a d
--outl e = Mut $ C (Val $ Inl $ Var Here) (shiftl e)
--
--outr : {a, b : Ty} -> CoTerm g (Sum a b) d -> CoTerm g b d
--outr e = Mut $ C (Val $ Inr $ Var Here) (shiftl e)
