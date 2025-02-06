module Simple.CBV.Term

import Simple.CBV.Ty

import Data.List.Elem
import Ctxs.SubList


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
    Pair : Value g a d -> Value g b d -> Value g (Ten a b) d
    Inl : {x, y : Ty} -> Value g x d -> Value g (Sum x y) d
    Inr : {x, y : Ty} -> Value g y d -> Value g (Sum x y) d
    Lam  : Cmd (a::g) (b::d) -> Value g (Imp a b) d
    FixV : Cmd (a::g) (a::d) -> Value g a d
    --    FixV : Cmd (a::g) (a::d) -> Value g a d

    Init : Value g One d
    Zero : Value g NAT d
    Succ : Value g NAT d -> Value g NAT d
    Nil : Value g LIST d
    Cons : Value g NAT d -> Value g LIST d -> Value g LIST d

  public export
  data CoTerm : Ctx -> Ty -> Ctx -> Type where
    CoVar : Elem a d -> CoTerm g a d
    Empty : CoTerm g a d
    Mut   : Cmd (a::g) d -> CoTerm g a d
    MatP  : {x, y : Ty} -> Cmd (x::y::g) d -> CoTerm g (Ten x y) d
    MatS  : {x : Ty} -> Cmd (x::g) d -> Cmd (y::g) d -> CoTerm g (Sum x y) d
    AppC  : Value g a d -> CoTerm g b d -> CoTerm g (Imp a b) d
    CaseList : Cmd g d
            -> Cmd (NAT :: LIST :: g) d
            -> CoTerm g LIST d

shiftl : CoTerm g ty d -> CoTerm (x :: g) ty d
shiftr : Term g ty d   -> Term g ty (a :: d)

-- identity function
id : {a : _} -> Cmd (a::g) (a::d)
id = C (Val $ Var Here) (CoVar Here)

-- trivial use of Mu
id' : {a : _} -> Cmd (a::g) (a::d)
id' = C (Mu id) (CoVar Here)

-- trivial muse of Mu~
id'' : {a : _} -> Cmd (a::g) (a::d)
id'' = C (Val $ Var Here) (Mut id)

fstl : {a, b : Ty} -> Term g (Ten a b) d -> Term g a d
fstl t = Mu $ C (shiftr t) (MatP $ C (Val $ Var Here) (CoVar Here))

outl : {a, b : Ty} -> CoTerm g (Sum a b) d -> CoTerm g a d
outl e = Mut $ C (Val $ Inl $ Var Here) (shiftl e)

outr : {a, b : Ty} -> CoTerm g (Sum a b) d -> CoTerm g b d
outr e = Mut $ C (Val $ Inr $ Var Here) (shiftl e)
