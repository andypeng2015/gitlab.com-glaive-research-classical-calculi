module Data.DPipeline

import public Data.Telescope.Telescope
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

appDCont : (p : DContPair a b) -> b p.fst
appDCont ((>>>) v c) = c v

public export
record DContPairM (m : Type -> Type) (x : Type) (y : x -> Type)  where
  constructor (|>>>)
  fst : m x
  cont : (v : x) -> y v

appContM : (p : DContPairM m b f) -> m (f bjkjkj)

record ContPair (x, y : Type)  where
  constructor (^^)
  fst : x
  cont : x -> y

runCont : ContPair x y -> y
runCont p = p.cont p.fst

private autobind infixr 0 ^^
export autobind infixr 0 >>>
export autobind infixr 0 |>>>

ToProd : Vect (S n) Type -> Type
ToProd (x :: []) = x
ToProd (x :: (y :: xs)) = ContPair x (assert_total $ ToProd (y :: xs))

ToImpl : Vect (S (S n)) Type -> Type
ToImpl (x :: y :: []) = x -> y
ToImpl (x :: y ::  z :: xs) = x -> ContPair y (ToProd (z :: xs))

First : Vect (S n) Type -> Type
First (x :: _) = x

Last : Vect (S n) Type -> Type
Last [x] = x
Last (_ :: x :: xs) = Last (x :: xs)

ToRun : (xs : Vect (S (S n)) Type) -> ToImpl xs -> First xs -> Last xs
ToRun (x :: y :: []) impl val = impl val
ToRun (x :: y :: z :: []) impl val = runCont (impl val)
ToRun (x :: y :: z :: w :: xs) impl val
    = let (aa ^^ bb) = impl val
      in ToRun (y :: z :: w :: xs) bb aa

test : ToImpl [String, Nat, Int, List Int] -> String -> List Int
test impl = ToRun [String, Nat, Int, List Int] impl

public export
ToSigma : Right.Telescope n -> Type
ToSigma [] = Unit
ToSigma (ty .- gamma) = DContPair ty (ToSigma . gamma)

public export
ToImpl' : Right.Telescope n -> Type
ToImpl' [] = Void
ToImpl' (ty .- gamma) = (x : ty) -> ToSigma (gamma x)

toImplRun' : ToImpl xs -> Last xs

parameters (m : Type -> Type) {auto inst : Monad m}
  public export
  ToSigmaM : Right.Telescope n -> Type
  ToSigmaM [] = Unit
  ToSigmaM (ty .- gamma)
      = DContPairM m ty (ToSigmaM . gamma)

  public export
  ToImplM : Right.Telescope n -> Type
  ToImplM [] = Void
  ToImplM (ty .- gamma) = (x : ty) -> ToSigmaM (gamma x)

  public export
  F : Right.Telescope (S n) -> Type
  F (x .- _) = x

  FSuc : (xs : Right.Telescope (S n)) -> {0 ty : Type} -> {0 tel : ty -> Right.Telescope n} ->
         xs === ((t : ty) .- tel t) -> F xs === t

  public export
  tail : (xs : Right.Telescope (S n)) -> F xs -> Right.Telescope n
  tail (ty .- gamma) x = gamma x

  0 tailSuc : (xs : Right.Telescope (S n)) -> {ty : Type} -> {tel : ty -> Right.Telescope n} ->
    (p : xs === ((t : ty) .- tel t)) -> (v : ty) -> tail xs (rewrite__impl Basics.id (FSuc xs p) v) === tel v
  tailSuc _ Refl v = Refl

  EnvZero : (xs : Right.Telescope 0) -> Right.Environment xs === Unit
  EnvZero [] = Refl

  ||| How to run the implementation of a telescope and obtain a
  ||| sigma-types with all the intermediate results
  export
  ToRun' : {n : _} -> (xs : Right.Telescope (S (S n)) ) ->
           (imp : ToImplM xs) -> (val : F xs) -> m (Environment (tail xs val))
  ToRun' {n = 0} (ty .- gamma) imp val with (imp val)
    ToRun' {n = 0} (ty .- gamma) imp val | res with (gamma val)
      ToRun' {n = 0} (ty .- gamma) imp val | (fst |>>> cont) | (x .- f) = do
        vx <- fst
        pure ( vx ** (rewrite EnvZero (f vx) in ()))
  ToRun' {n = S n} (ty .- gamma) imp val with (imp val)
    ToRun' (ty .- gamma) imp val | res with (gamma val) proof q
      ToRun' (ty .- gamma) imp val | (vx |>>> cont) | (ty' .- tel) = do
        vy <- vx
        gn <- ToRun' (gamma val) (rewrite q in cont) (rewrite q in vy)
        let gn' = replace {p = Environment} (tailSuc _ q vy) gn
        pure (vy ** gn')
