module Data.DPipeline

import public Data.Telescope.Telescope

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

    public export
    data DPipelineF : (Type -> Type) -> Right.Telescope n -> Type where
      End : {0 t : Type} -> {0 f : t -> Type} ->
            ((x : t) -> m (f x)) ->
            DPipelineF m {n = 2} ((x : t) .- (_ : f x) .- Nil)
      And :
             {0 ts : Right.Telescope n} -> {0 f : Right.Environment ts -> Type} ->
             DPipelineF m ts ->
             ((x : Right.Environment ts) -> m (f x)) ->
             DPipelineF m (Dependent.snoc ts f)

    public export
    AndC :
             {0 ts : Right.Telescope n} -> {0 f : Type} ->
             DPipelineF m ts ->
             ((x : Right.Environment ts) -> m f) ->
             DPipelineF m (Dependent.snoc ts (const f))

