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

public export
Swap : (ctx -> ty -> ctx -> Type) -> ctx -> ctx -> ty -> Type 
Swap p g d a = p g a d

data Map : a -> b -> List (a, b) -> Type where 
  Here  : Map a b ((a, b) :: ls)
  There : Map a b ls -> Map a b (x::ls)

mutual 
  public export
  data Cmd : Ctx -> Ctx -> Type where 
    C : {a : Ty} -> Term g a d -> CoTerm g a d -> Cmd g d

    Let : {a : Ty} -> Value g a d -> Cmd (a::g) d -> Cmd g d
    LetRec : {a : Ty} -> Value (a::g) a d -> Cmd (a::g) d -> Cmd g d

  public export
  data Term : Ctx -> Ty -> Ctx -> Type where
    Val  : Value g a d  -> Term g a d
    Mu   : {a : Ty} -> Cmd g (a::d) -> Term g a d

  public export
  data Value : Ctx -> Ty -> Ctx -> Type where    
    Var  : Elem a g -> Value g a d
    Pairs : All (Swap Value g d) as -> Value g (NTen as) d
    Inj   : {ty : Ty} -> Elem ty tys -> Value g ty d -> Value g (NSum tys) d
    InjV  : Map s ty cases -> Value g ty d  -> Value g (Variant cases) d

    Lam  : {a, b : Ty} -> Cmd (a::g) (b::d) -> Value g (Imp a b) d
    FixV : Cmd (a::g) (a::d) -> Value g a d
    FixV' : Value (a::g) a d -> Value g a d 

    Zero : Value g NAT d 
    Succ : Value g NAT d -> Value g NAT d 
    Nil : Value g LIST d
    Cons : Value g NAT d -> Value g LIST d -> Value g LIST d 

  public export
  data CoTerm : Ctx -> Ty -> Ctx -> Type where
    CoVar : Elem a d -> CoTerm g a d
    Empty : CoTerm g a d
--    FixM : CoTerm (a::g) a d -> CoTerm g a d 

    Mut   : {a : Ty} -> Cmd (a::g) d -> CoTerm g a d
    MatchNPair : {tys : List Ty} -> Cmd (tys ++ g) d -> CoTerm g (NTen tys) d 

    MatchCase : {tys : List Ty} -> All (\ty => Cmd (ty::g) d) tys -> CoTerm g (NSum tys) d

    MatchVar  : Cases g tys d -> CoTerm g (Variant tys) d
--    MatchVar  : All (\ty => Cmd (ty::g) d) tys -> CoTerm g (Variant tys) d
    
    AppC  : Value g a d -> CoTerm g b d -> CoTerm g (Imp a b) d
    CaseList : Cmd g d
            -> Cmd (NAT :: LIST :: g) d
            -> CoTerm g LIST d

  data Cases : List Ty -> List (Pair String Ty) -> List Ty -> Type where
    None : Cases g [] d
    Extend : (branch : Cmd  (ty::g)                      d)
         ->  (rest   : Cases      g                 kvs  d)
         -> Cases      g ((label, ty) :: kvs) d


rec : ((g, a) -> a) -> g -> a

mapList : (a -> b) -> List a -> List b 
mapList f = rec $ \case 
  (Nil, l2) => l2 
  (l::l1, l2) => f l :: l2 

MatP  : Cmd (x::y::g) d -> CoTerm g (NTen [x, y]) d
--MatP c = MatchNPair (Left $ Left idCovR) c 

-- this is not quite correct - `a` needs to be a single list, not both of them
mapList' : Cmd [Imp NAT NAT, LIST] [LIST]
mapList' = C (Val $ FixV' {a=NTen [LIST, LIST]} (Var Here)) 
  (MatP ?cmd)

-- this might be correct?
mapList'' : Cmd [Imp NAT NAT, LIST] [LIST]
mapList'' = C (Val $ FixV' {a=LIST} (Var Here)) 
  (Mut (C (Val $ Pairs [Var Here, (Var $ There $ There $ Here)]) 
    (MatP ?m)))

--  data Cases : List Ty -> List (Pair String Ty) -> List Ty -> Type where
--    Singleton : (branch : Cmd  (ty::g)  d)
--                       -> Cases g [(label, ty)] d
--
--    Extend : (branch : Cmd  (ty::g)                     d)
--          -> (rest   : Cases      g                 kvs  d)
--                    -> Cases      g ((label, ty) :: kvs) d

Init : Value g One d 
Init = Pairs []

idCovR : Cover [] g g


UnitElim  : Cmd g d -> CoTerm g One d
--UnitElim c = MatchNPair idCovR c 

ZeroElim : CoTerm g Zero d 
--ZeroElim = MatchCase []

MatS  : Cmd (x::g) d -> Cmd (y::g) d -> CoTerm g (NSum [x, y]) d 
--MatS left right = MatchCase [left, right]

-- Mut is the unary version of NSum - Huh. 
Mut'   : Cmd (a::g) d -> CoTerm g (NSum [a]) d
--Mut' c = MatchCase [c]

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
