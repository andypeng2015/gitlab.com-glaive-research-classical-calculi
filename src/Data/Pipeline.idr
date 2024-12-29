module Data.Pipeline

import Data.List.Quantifiers
import Debug.Trace

public export
PipelineSig : Type
PipelineSig = List Type


public export
data Pipeline : PipelineSig -> (start, end : Type) -> Type where
  Fn : (a -> b) -> Pipeline [a, b] a b
  (::) : (a -> b) -> Pipeline xs b c  -> Pipeline (a :: xs) a c

public export
toFn : Pipeline _ a b -> a -> b
toFn (Fn f) y = f y
toFn (f :: x) y = toFn x (f y)

fromFn : (a -> b) -> Pipeline [a, b] a b
fromFn f = Fn f

export
compose : Pipeline xs a b -> Pipeline (b :: ys) b c -> Pipeline (xs ++ ys) a c
compose (Fn f) y = f :: y
compose (f :: x) y = f :: (compose x y)

namespace Effect
  public export
  data PipelineF : (f : Type -> Type) -> PipelineSig -> (start, end : Type) -> Type where
    FnF : (a -> f b) -> PipelineF f [a, b] a b
    (::) : (a -> f b) -> PipelineF f xs b c -> PipelineF f (a :: xs) a c

  export
  toEff : Monad f => PipelineF f xs a b -> a -> f b
  toEff (FnF g) y = g y
  toEff (g :: x) y = g y >>= toEff x

  export
  fromEff : (a -> f b) -> PipelineF f [a, b] a b
  fromEff = FnF

  export
  traceF : Monad f => PipelineF f xs a b -> (ss : All Show xs) => a -> f b
  traceF (FnF g) y {ss = s1 :: _} = trace (show y) (g y)
  traceF (g :: x) y {ss = s1 :: _} =  (g y >>= trace (show y) (traceF x))

