module Data.DPipeline

import public Data.Telescope.Telescope
import Data.Vect

import Debug.Trace

export typebind infixr 0 .-
%hide Data.Telescope.Telescope.infixr.(.-)

%default total 

public export
record Interface where
  constructor I
  msg : Type
  rsp : msg -> Type

public export
record Value (i : Interface) (out : Type) where
  constructor V
  val : i.msg
  cont : i.rsp val -> out

public export
record DContPair (x : Type) (y : x -> Type)  where
  constructor (>>>)
  fst : x
  cont : (v : x) -> y v

appDCont : (p : DContPair a b) -> b p.fst
appDCont ((>>>) v c) = c v

public export
record DContPair' (x, y : Type) (f : y -> Type)  where
  constructor (|>>>)
  fst : x
  cont : (v : y) -> f v

record DLens (i, j : Interface) where
  constructor MkDLens
  m : (x : i.msg) -> Value j (i.rsp x)

record DContPairMor {x, y, x', y' : Type} {f : y -> Type} {f' : y' -> Type} (p1 : DContPair' x y f) (p2 : DContPair' x' y' f') where
  mapVal : x -> x'
  mapCont : y -> y'
  mapCont' : {v : y} -> f v -> f' (mapCont v)

public export
DContPairM : (m : Type -> Type) -> (x : Type) -> (y : x -> Type) -> Type
DContPairM m x f = DContPair' (m x) x f

ContPair : (x, y : Type) -> Type
ContPair x y = DContPair' x x (const y)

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
    = let (aa |>>> bb) = impl val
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

public export
HasShow : (Right.Telescope xs) -> Type
HasShow [] = Unit
HasShow (ty .- gamma) = (Show ty, (x : ty) -> HasShow (gamma x))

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

  export
  ToTrace' : {n : _} -> (xs : Right.Telescope (S (S n)) ) -> (s : HasShow xs) =>
           (imp : ToImplM xs) -> (val : F xs) -> m (Environment (tail xs val))
  ToTrace' {n = 0} {s} (ty .- gamma) imp val with (imp val)
    ToTrace' {n = 0} {s} (ty .- gamma) imp val | res with (gamma val) proof p
      ToTrace' {n = 0} {s = (s, ss)} (ty .- gamma) imp val | (fst |>>> cont) | (x .- f) = do
        vx <- fst
        trace (show val) (pure ())
        let (sx, sn') = replace {p = HasShow} (p) (ss val)
        trace (show vx) (pure ())
        pure ( vx ** (rewrite EnvZero (f vx) in ()))
  ToTrace' {n = S n} {s} (ty .- gamma) imp val with (imp val)
    ToTrace' {s} (ty .- gamma) imp val | res with (gamma val) proof q
      ToTrace' {s = (s, ss)} (ty .- gamma) imp val | (vx |>>> cont) | (ty' .- tel) = do
        vy <- vx
        trace (show val) (pure ())
        gn <- ToTrace' {s = ss val} (gamma val) (rewrite q in cont) (rewrite q in vy)
        let gn' = replace {p = Environment} (tailSuc _ q vy) gn
        pure (vy ** gn')

