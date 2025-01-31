module ExpSubst.Polymorphic.Polar.Derivation

import ExpSubst.Polymorphic.Polar.Scoped as Scoped

import ExpSubst.Polymorphic.Polar.Ty
import ExpSubst.Polymorphic.Polar.Kind
import ExpSubst.Polymorphic.Polar.Ctx
import Data.List.Elem
import Ctxs.Ctx1
import Ctxs.MaybeQuantifiers
import Data.List.Quantifiers


--public export
--Map : List Name -> List (Maybe Ex) -> Type
--Map = Map String ?xxl

--data Map : (a, b : Type) -> Ctx1 a -> List (Maybe b) -> Type where
--  Nil : Map a b [] []
--  Cons : (s : a) -> (el : Maybe b) -> Map a b as bs -> Map a b (s::as) (el::bs)

--public export
--Ctx1 : Ctx -> Type
--Ctx1 ctx = Ctx1 (Name, Kind) ctx

public export
Ty' : (Ctx, Kind, Ctx) -> Type
Ty' (g, k, d) = Ty g k d

---- Map with List of Variables - need Ctx1
--data Map1 : List Name -> All (AllM Ty') as -> Type where
--  Nil : Map1 [] []
--  Cons : (s : Name) -> (ty : Ty' el) -> Map1 ns tys
--      -> Map1 (s::ns) (Some {x=el} ty::tys)
--  Skip : (s : String) -> Map1 ns tys -> Map1 (s::ns) (Nil::tys)

public export
data Map1 : Ctx1 (Name, Kind) ns -> All (AllM Ty') as -> Type where
  Nil : Map1 [] []
  Cons : (s : (Name, Kind)) -> (ty : Ty' el) -> Map1 ns tys
      -> Map1 (s::ns) (Some {x=el} ty::tys)
  Skip : (s : (Name, Kind)) -> Map1 ns tys -> Map1 (s::ns) (Nil::tys)


--ElemMap : {el : (Ctx, (Kind, Ctx))}  -> (s : Name) -> (b : Ty' el)
-- {el : (Ctx, (Kind, Ctx))} ->
mutual
  public export
  data Cmd : {ls, rs : Ctx} -> {k : Kind} -> (g : Ctx1 ls) -> (d : Ctx1 rs)
            -> Map1 {ns=ls} g gNames -> Map1 {ns=rs} d dNames
            -> Cmd {ls, rs} k g d -> Type where
    C : Term {ls, rs, k} g d mg md term ty -> Match {ls, rs, k} g d mg md match ty
      -> Cmd {ls, rs, k} g d mg md (C term coterm)

  public export
  data Term : {ls, rs : Ctx} ->  {k : Kind} -> (g : Ctx1 ls) -> (d : Ctx1 rs)
            -> Map1 {ns=ls} g gNames -> Map1 {ns=rs} d dNames
            -> Term {ls, rs} g k d -> Ty ls k rs -> Type where
    Val : Value {ls, rs, k} g d mg md val ty -> Term {ls, rs, k} g d mg md (Val val) ty
    Mu : Cmd  {ls, rs, k} g ((s, k)::d) mg (Cons (s, k) ty md) cmd
      -> Term {ls, rs, k} g d mg md (Mu s cmd) ty'

  public export
  data Value : {ls, rs : Ctx} -> {k : Kind} -> (g : Ctx1 ls) -> (d : Ctx1 rs)
            -> Map1 {ns=ls} g gNames -> Map1 {ns=rs} d dNames
            -> Value {ls, rs} g k d -> Ty ls k rs -> Type where

--    Var : {g : Map gs gtys} -> (e : Elem s gs) -> (prf : Elem (Just (E   ty)) gtys) -> DerivValue ks g d v ty

    -- substitution in Value
--    Pack  : DerivValue ks g d v (subst1t f a)       -> DerivValue ks g d (Pack a v) (Exists k f)
--    In    : DerivValue ks g d v (subst1t f (Fix f)) -> DerivValue ks g d (In v) (Fix f)

  public export
  data Match : {ls, rs : Ctx} -> {k : Kind} -> (g : Ctx1 ls) -> (d : Ctx1 rs)
            -> Map1 {ns=ls} g gNames -> Map1 {ns=rs} d dNames
            -> Match {ls, rs} g k d -> Ty ls k rs -> Type where

--    Unpack  : DerivCmd (k :: ks) (Cons v (Just (E f)) g) d cmd
--      -> DerivCoTerm ks g d (Unpack k v cmd) (Exists k f)






{-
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
