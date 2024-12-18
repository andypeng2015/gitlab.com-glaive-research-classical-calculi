module Polymorphic.Polarised.Ty

import Data.List.Elem 

public export
data Kind : Type where 
  Set : Kind 
  Op : Kind 
  Prod : Kind -> Kind -> Kind

public export
Ctx : Type 
Ctx = List Kind 

public export
data Ty : List Kind -> Kind -> List Kind -> Type where 
  TVar   : Elem a g -> Ty g a d
  TCoVar : Elem a d -> Ty g a d 
  Zero : Ty g k d
  One  : Ty g k d
  (~>) : Ty g k d -> Ty g k d -> Ty g k d
  (+)  : Ty g k d -> Ty g k d -> Ty g k d
  Ten  : Ty g k d -> Ty g k d -> Ty g k d
  Fix    : Ty (k :: g) k d -> Ty g k d
  Exists : Ty (s :: g) k d -> Ty g k d
  Forall : Ty g k (s :: d) -> Ty g k d


public export
data Env : Ctx -> Ctx -> Ctx -> Type where 
  NilV  : Env g [] d 
  ConsV : Ty g a d -> Env g g' d -> Env g (a::g') d 

public export
data CoEnv : Ctx -> Ctx -> Ctx -> Type where 
  NilC  : CoEnv g Nil d 
  ConsC : Ty g a d -> CoEnv g d' d -> CoEnv g (a :: d') d 

{- What should this be?

namespace Split
  mutual
    data Cmd : Ctx -> Ctx -> Type where 
      C : Term g a d -> CoTerm g a d -> Cmd g d

    public export
    data Term : Ctx -> Kind -> Ctx -> Type where
      Var  : Term [a] a []
      Mu   : Cmd g (a::d) -> Term g a d

    public export
    data Value : Ctx -> Kind -> Ctx -> Type where    
      Pair : Value g a d -> Value g b d -> Value g (Prod a b) d
      Exists : (s : Kind) -> Value (s :: g) k d -> Value g k d 

    public export
    data CoTerm : Ctx -> Kind -> Ctx -> Type where
      CoVar  : CoTerm [] a [a]
      Mut    : Cmd (a::g) d -> CoTerm g a d
      Forall : {s : Kind} -> CoTerm (s :: g) k d -> CoTerm g k d 



