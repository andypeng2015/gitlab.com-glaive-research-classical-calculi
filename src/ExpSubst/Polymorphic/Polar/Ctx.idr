module ExpSubst.Polymorphic.Polar.Ctx

import Data.List.Elem
import ExpSubst.Polymorphic.Polar.Kind
import Ctxs.Ctx1
import Data.List.Quantifiers
import Data.Singleton

import Data.List.Quantifiers

%hide Data.List1.infixr.(:::)

public export
Ctx : Type
Ctx = List (Name, Kind)

public export
Map : a -> b -> List (a, b) -> Type
Map a b xs = Elem (a, b) xs

public export
Ctx1 : Ctx -> Type
Ctx1 ctx = Ctx1 (Name, Kind) ctx

public export
curry2 : (a -> b -> c -> d) -> (a, b, c) -> d
curry2 f (a, b, c) = f a b c

public export
record BiContext where
  constructor MkBicontext
  name : String
  fwdContext : Ctx
  bwdContext : Ctx

%unbound_implicits off
public export
data IxElem : (p : BiContext -> Type) ->
              {0 bictx : BiContext} -> p bictx -> {0 xs : List BiContext} ->
              All p xs -> Type where
  Z : {0 p : BiContext -> Type} -> {0 bictx : BiContext} -> {0 a : p bictx} ->
      {0 xs : List BiContext} ->
      {0 as : All p xs} ->
      IxElem p {bictx} a (a :: as)
  S : {0 p : BiContext -> Type} -> {0 bictx : BiContext} -> {0 a, b : p bictx} ->
      {0 xs : List BiContext} ->
      {0 as : All p xs} ->
      IxElem p a as ->
      IxElem p a (b :: as)

public export
record NCtxs (c : BiContext) where
  constructor MkNCtxs
  kind : Kind
  ctxg : Ctx1 (Name, Kind) c.fwdContext
  ctxd : Ctx1 (Name, Kind) c.bwdContext

public export
record Ctxs' (ctxa : Ctx) (ctxb : Ctx) where
  constructor MkCtxs
  kind : Kind
  ctxg : Ctx1 (Name, Kind) ctxa
  ctxd : Ctx1 (Name, Kind) ctxb

public export
Ctxs : (Ctx, Ctx) -> Type
Ctxs (g, d) = Ctxs' g d

public export
Map1 : {0 a, b : Type} -> {ks : List (a, b)} -> a -> b -> Ctx1 (a, b) ks -> Type
Map1 {ks} a b ctx1 = Elem1 {ks} (a, b) ctx1
