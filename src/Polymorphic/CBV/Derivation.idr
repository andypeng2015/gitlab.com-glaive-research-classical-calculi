import Polymorphic.CBV.Term
import Ctxs.Thin 
import Ctxs.Map

import Polymorphic.Ty
import Polymorphic.Ctx
import Polymorphic.CBV.Scoped
import Data.List.Elem 

import Decidable.Equality

public export
data Ex : Type where 
  E : Ty g k -> Ex 

public export
DecEq Ex where 
  decEq = ?oops

public export
Map : List Name -> List (Maybe Ex) -> Type 
Map = Map String Ex  

mutual
  public export
  data DerivCmd : {gs, ds : Names} -> (ks : List Kind) -> Map gs gtys -> Map ds dtys -> Cmd ks gs ds -> Type where
    C : DerivTerm ks g d term ty -> DerivCoTerm ks g d coterm ty -> DerivCmd ks g d (C term coterm)

  public export
  data DerivTerm : (ks : List Kind) -> Map gs gtys -> Map ds dtys -> Term ks gs ds -> Ty ks k -> Type where 
    Val  : DerivValue ks g d val ty ->  DerivTerm ks g d (Val val) ty
    Mu   : DerivCmd ks g (Cons v (Just $ E a) d) cmd -> DerivTerm ks g d (Mu v cmd) a

  public export
  data DerivValue : (ks : List Kind) -> Map gs gtys -> Map ds dtys -> Value ks gs ds -> Ty ks k -> Type where 
    Var : {g : Map gs gtys} -> (e : Elem s gs) -> (prf : Elem (Just (E   ty)) gtys) -> DerivValue ks g d v ty

    -- substitution in Value
    Pack  : DerivValue ks g d v (subst1t f a)       -> DerivValue ks g d (Pack a v) (Exists k f)
    In    : DerivValue ks g d v (subst1t f (Fix f)) -> DerivValue ks g d (In v) (Fix f)

  -- TODO: To fix 'x', add a notion of Map for type contexts 
  data DerivCoTerm : (ks : List Kind) -> Map gs gtys -> Map ds dtys -> CoTerm ks gs ds -> Ty ks k -> Type where 
    Unpack  : DerivCmd (k :: ks) (Cons v (Just (E f)) g) d cmd 
      -> DerivCoTerm ks g d (Unpack k v cmd) (Exists k f)
--    Out   : DerivCmd ks (subst1t f (Fix f) :: g) d cmd -> DerivCoTerm ks g d (Out cmd) (Fix f)


