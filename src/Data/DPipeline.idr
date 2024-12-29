module Data.DPipeline

import public Data.Telescope.Telescope
import Data.Fin
import Data.Vect

export typebind infixr 0 .-
%hide Data.Telescope.Telescope.infixr.(.-)

public export
data DPipeline : Right.Telescope n -> Type where
  End : (t : Type) ->
        DPipeline {n = S Z} ((x : t) .- Nil)
  And :
         {0 ts : Right.Telescope n} -> {0 f : Right.Environment ts -> Type} ->
         ((x : Right.Environment ts) -> f x) ->
         DPipeline ts ->
         DPipeline (snoc ts f)


namespace Dependent

    public export
    empty : (0 gamma : Right.Telescope Z) -> Environment gamma
    empty {gamma = []} = ()

    public export
    snoc : (gamma : Right.Telescope k) -> (Environment gamma -> Type) -> Right.Telescope (S k)
    snoc [] tau   = (_ : tau ()) .- []
    snoc (sigma .- gamma) tau = (v : sigma) .- Dependent.snoc (gamma v) (\ env => tau (v ** env))

    toFn : Left.Telescope n -> Type
    toFn [] = Void
    toFn (gamma -. ty) = ?toFn_rhs_1

    public export
    ToSig : {n : Nat} -> Right.Telescope (S n) -> Type
    ToSig {n = 0} (ty .- gamma) = ty
    ToSig {n = (S k)} (ty .- gamma) = (x : ty) -> Right.Environment (gamma x)

    public export
    data DPipelineF : {n : Nat} -> (Type -> Type) -> Right.Telescope n -> Type where
      Start : {0 t : Type} -> {0 f : t -> Type} ->
        ((x : t) -> m (f x)) ->
        DPipelineF m {n = 2} ((x : t) .- (_ : f x) .- Nil)
      AndThen :
        {0 ts : Right.Telescope n} -> {0 f : Right.Environment ts -> Type} ->
        (args : DPipelineF m ts) ->
        ((x : Right.Environment ts) -> m (f x)) ->
        DPipelineF m (Dependent.snoc ts f)

    ToFlat : {n : Nat} -> Right.Telescope (S n) -> Type
    ToFlat {n = 0} (ty .- gamma) = ty
    ToFlat {n = (S k)} (ty .- gamma) = (x : ty) -> ?ToFlat_rhs_2

    export typebind infixr 0 *^

    (*^) : {0 s : Type} -> {0 f : s -> Type} -> (x : s) -> f x -> DPair s f
    (*^) = MkDPair

    test : ToSig ((x : Nat) .- (t : Fin x) .- (_ : Vect x String) .- Right.Nil)
    test x = MkDPair ?aa ?bb

    public export
    AndC :
             {0 ts : Right.Telescope n} -> {0 f : Type} ->
             DPipelineF m ts ->
             ((x : Right.Environment ts) -> m f) ->
             DPipelineF m (Dependent.snoc ts (const f))

record (***) (x : Type) (f : x -> Type) where
  constructor (&&)
  base : x
  fiber : f base

data Pipeline : List Type -> Type where
  Fn : (a -> b) -> Pipeline [a, b]
  (::) : (a -> b) -> Pipeline (b :: xs) -> Pipeline (a :: b :: xs)

public export
record DContPair (x : Type) (y : x -> Type)  where
  constructor (>>>)
  fst : x
  cont : (v : x) -> y v

public export
record DContPairM (m : Type -> Type) (x : Type) (y : x -> Type)  where
  constructor (|>>>)
  fst : m x
  cont : (v : x) -> (y v)

record ContPair (x, y : Type)  where
  constructor (^^)
  fst : x
  cont : x -> y

private autobind infixr 0 ^^
export autobind infixr 0 >>>
export autobind infixr 0 |>>>

ToProd : List Type -> Type
ToProd [] = Unit
ToProd (x :: []) = x
ToProd (x :: (y :: xs)) = ContPair x (ToProd (y :: xs))

ToImpl : List Type -> Type
ToImpl [] = Void
ToImpl (x :: []) = x
ToImpl (x :: (y :: xs)) = x -> ToProd (y :: xs)

public export
ToSigma : Right.Telescope n -> Type
ToSigma [] = Unit
ToSigma (ty .- gamma) = DContPair ty (ToSigma . gamma)

public export
ToImpl' : Right.Telescope n -> Type
ToImpl' [] = Void
ToImpl' (ty .- gamma) = (x : ty) -> ToSigma (gamma x)

parameters (m : Type -> Type)
  public export
  ToSigmaM : Right.Telescope n -> Type
  ToSigmaM [] = Unit
  ToSigmaM (ty .- gamma)
      = DContPairM m ty (ToSigmaM . gamma)

  public export
  ToImplM : Right.Telescope n -> Type
  ToImplM [] = Void
  ToImplM (ty .- gamma) = (x : ty) -> ToSigmaM (gamma x)

test2 : ToImpl [String, Nat, Int, String]
test2 input = (x := length input) ^^
              (ay := cast x) ^^
              show ay

