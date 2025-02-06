module ExpSubst.Polymorphic.Polar.Derivation2

import ExpSubst.Polymorphic.Polar.Scoped2 as Scoped

import ExpSubst.Polymorphic.Polar.Ty
import ExpSubst.Polymorphic.Polar.Kind
import ExpSubst.Polymorphic.Polar.Ctx
import Data.List.Elem
import Ctxs.Ctx1
import Ctxs.MaybeQuantifiers
import Data.List.Quantifiers
import Ctxs.Map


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

-- using `as` to track each individual type context
--public export
--data Map1 : Ctx1 (Name, Kind) ns -> All (AllM $ Ty') as -> Type where
--  Nil : Map1 [] []
--  Cons : (s : Name) -> (k : Kind) -> (ty : Ty a k b) -> Map1 {as} ns tys
--      -> Map1 {as=Just (a, k, b)::as} ((s, k)::ns) (Some {x=(a, k, b)} ty::tys)
--  Skip : (s : (Name, Kind)) -> Map1 {as} ns tys -> Map1 {as=Nothing::as} (s::ns) (Nil::tys)

-- all type contexs are smooshed into one
public export
data CtxTy : List (Ctx, Ctx) -> List (Name, Kind) -> Type where
  Nil1   : CtxTy [] []
  Cons1  : (s : Name) -> Maybe (Ty g k d) -> CtxTy ctxs ks -> CtxTy ((g, d) :: ctxs) ks
  (:::) : (s : Name) -> (k : Kind) -> CtxTy ctxs ks -> CtxTy ctxs ((s, k) :: ks)


--public export
--data Map1 : Ctx1 (Name, Kind) ns -> CtxTy ns -> Type where
--  Nil : Map1 [] Nil1
--  Cons : (s : Name) -> (k : Kind) -> (ty : Ty a k b) -> Map1 ns tys
--      -> Map1 ((s, k)::ns) (Cons1 s (Just ty) tys)
--  Skip : (s : Name) -> (k : Kind) -> Map1 ns tys
--      -> Map1 ((s, k)::ns) (Cons1 s Nothing tys)

public export
data Map2 : Ctx2 ctxs ns -> CtxTy ctxs ns -> Type where
  Nil2 : Map2 [] Nil1
  Cons2 : (s : Name) -> (k : Kind) -> {a, b : Ctx} -> (ty : Ty a k b) -> Map2 {ctxs} ns tys
      -> Map2 {ctxs=(a, b)::ctxs} (Cons2 (s, k) a b ns) (Cons1 s (Just ty) tys)
--  Skip2 : (s : Name) -> (k : Kind) -> Map2 ns tys
--      -> Map2 ((s, k)::ns) (Cons1 s Nothing tys)


mutual
  public export
  data Cmd : (k : Kind) -> (g : Ctx2 ctxs ls) -> (d : Ctx2 ctxs' rs)
            -> Map2 {ns=ls} g gtys -> Map2 {ns=rs} d dtys
            -> Cmd {ls, rs} k g d -> Type where
    C : Term {ls, rs} k g d mg md term ty -> Match {ls, rs} k g d mg md match ty
      -> Cmd {ls, rs} k g d mg md (C term coterm)

  public export
  data Term : (k : Kind) -> (g : Ctx2 ctxs ls) -> (d : Ctx2 ctxs' rs)
            -> Map2 {ns=ls} g gtys -> Map2 {ns=rs} d dtys
            -> Term {ls, rs} g k d -> Ty ls k rs -> Type where
    Val : Value {ls, rs} k g d mg md val ty -> Term {ls, rs} k g d mg md (Val val) ty
    Mu : Cmd  {ls, rs} k g (Cons2 (s, k) ls rs d) mg (Cons2 s k ty md) cmd
      -> Term {ls, rs} k g d mg md (Mu s ls rs cmd) ty

  public export
  data Value : (k : Kind) -> (g : Ctx2 ctxs ls) -> (d : Ctx2 ctxs' rs)
            -> Map2 {ns=ls} g gtys -> Map2 {ns=rs} d dtys
            -> Value {ls, rs} g k d -> Ty ls k rs -> Type where

--    Inl   : Value {ls, rs} g k d mg md val tx -> Value {ls, rs} g k d mg md (Inl val) (Variant [(sx, tx), (sy, ty)])
--    Inr   : Value {ls, rs} g k d mg md val ty -> Value {ls, rs} g k d mg md (Inr val) (Variant [(sx, tx), (sy, ty)])
--    Triv : Value {ls, rs} g k d mg md Triv One

--    Var : {g : Map gs gtys} -> (e : Elem s gs) -> (prf : Elem (Just (E   ty)) gtys) -> DerivValue ks g d v ty

    -- substitution in Value
--    Pack  : DerivValue ks g d v (subst1t f a)       -> DerivValue ks g d (Pack a v) (Exists k f)
--    In    : DerivValue ks g d v (subst1t f (Fix f)) -> DerivValue ks g d (In v) (Fix f)

  public export
  data Match : (k : Kind) -> (g : Ctx2 ctxs ls) -> (d : Ctx2 ctxs' rs)
            -> Map2 {ns=ls} g gtys -> Map2 {ns=rs} d dtys
            -> Match {ls, rs} g k d -> Ty ls k rs -> Type where


{- Cmd w/ Map1
mutual
  public export
  data Cmd : (k : Kind) -> (g : Ctx1 ls) -> (d : Ctx1 rs)
            -> Map1 {ns=ls} g gtys -> Map1 {ns=rs} d dtys
            -> Cmd {ls, rs} k g d -> Type where
    C : Term {ls, rs} k g d mg md term ty -> Match {ls, rs} k g d mg md match ty
      -> Cmd {ls, rs} k g d mg md (C term coterm)

  public export
  data Term : (k : Kind) -> (g : Ctx1 ls) -> (d : Ctx1 rs)
            -> Map1 {ns=ls} g gtys -> Map1 {ns=rs} d dtys
            -> Term {ls, rs} g k d -> Ty ls k rs -> Type where
    Val : Value {ls, rs} k g d mg md val ty -> Term {ls, rs} k g d mg md (Val val) ty
    Mu : Cmd  {ls, rs} k g ((s, k)::d) mg (Cons {a=ls, b=rs} s k ty md) cmd
      -> Term {ls, rs} k g d mg md (Mu s cmd) ty

  public export
  data Value : (k : Kind) -> (g : Ctx1 ls) -> (d : Ctx1 rs)
            -> Map1 {ns=ls} g gtys -> Map1 {ns=rs} d dtys
            -> Value {ls, rs} g k d -> Ty ls k rs -> Type where

    Inl   : Value {ls, rs} g k d mg md val tx -> Value {ls, rs} g k d mg md (Inl val) (Variant [(sx, tx), (sy, ty)])
    Inr   : Value {ls, rs} g k d mg md val ty -> Value {ls, rs} g k d mg md (Inr val) (Variant [(sx, tx), (sy, ty)])
    Triv : Value {ls, rs} g k d mg md Triv One

--    Var : {g : Map gs gtys} -> (e : Elem s gs) -> (prf : Elem (Just (E   ty)) gtys) -> DerivValue ks g d v ty

    -- substitution in Value
--    Pack  : DerivValue ks g d v (subst1t f a)       -> DerivValue ks g d (Pack a v) (Exists k f)
--    In    : DerivValue ks g d v (subst1t f (Fix f)) -> DerivValue ks g d (In v) (Fix f)

  public export
  data Match : (k : Kind) -> (g : Ctx1 ls) -> (d : Ctx1 rs)
            -> Map1 {ns=ls} g gtys -> Map1 {ns=rs} d dtys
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
