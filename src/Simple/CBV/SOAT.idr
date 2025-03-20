import Simple.CBV.Ty
import Simple.CBV.Term as Core
import Data.List.Elem
import Ctxs.Run
import Data.List.Quantifiers
import Data.Fin
import Data.Vect

data Elem2 : a -> b -> List a -> List b -> Type where
  Here2 : Elem2 x y (x :: xs) (y :: ys)
  There2 : Elem2 x y xs ys -> Elem2 x y (z :: xs) (w :: ys)

data All2 : {a, b : Type} -> (p : a -> b -> Type) -> List a -> List b -> Type where
  Nil : All2 p [] []
  Cons : {x : a} -> {y : b} -> (px : p x y) -> (pxs : All2 p xs ys) -> All2 p (x :: xs) (y :: ys)


indexAll2: All2 p xs ys -> Elem2 x y xs ys -> p x y
indexAll2 (Cons px pxs) Here2 = px
indexAll2 (Cons px pxs) (There2 z) = indexAll2 pxs z


concats : List (List a) -> List a
concats [] = []
concats ([] :: xs) = concats xs
concats ((x :: ys) :: xs) = x :: concats (ys :: xs)

mutual
  data Cmd : List (Ctx, Ctx) -> (Ctx, Ctx) -> Type where
    C : {a : Ty} -> Term ctx2 g a d -> CoTerm ctx2 g a d -> Cmd ctx2 (g, d)
    Var2 : Elem (g, d) ctx2 -> Cmd ctx2 (g, d)

  data Term : List (Ctx, Ctx) -> Ctx -> Ty -> Ctx -> Type where
    Val  : Value g a d  -> Term ctx2 g a d
    Mu   : Cmd ctx2 (g, (a::d)) -> Term ctx2 g a d

  data Value : List (Ctx, Ctx) -> Ctx -> Ty -> Ctx -> Type where
    Var  : Elem a g -> Value ctx2 g a d

  data CoTerm : List (Ctx, Ctx) -> Ctx -> Ty -> Ctx -> Type where
    CoVar : Elem a d -> CoTerm ctx2 g a d
    Mut   : Cmd ctx2 (a::g, d) -> CoTerm ctx2 g a d


--data LowerTriangular : (a -> Type) -> List a -> Type where
--  Lin : LowerTriangular p []
--  (:<) : LowerTriangular p as -> All p (a :: as) -> LowerTriangular p (a :: as)

data LowerTriangular : List (Ctx, Ctx) -> Type where
  Lin : LowerTriangular []
  (:<) : LowerTriangular as -> Cmd as (g, d) -> LowerTriangular ((g, d) :: as)

-- TODO: Cmd as a -> LowerTriangular (a :: as) has problems when pattern-matching later
inits : List a -> List (List a)
inits [] = [[]]
inits (x :: xs) = [] :: map (x ::) (inits xs)

data Scope : Type -> String -> Type where
  InScope : (s : String) -> a -> Scope a s

firsts : Eq a => List a -> List a
firsts [] = []
firsts (x::xs) = x :: firsts (filter (/= x) xs)

not : Cmd [] ([a], [b])

and : Cmd [([a], [b])] ([c], [d])

ex2' : LowerTriangular [([a], [b]), ([c], [d])]
ex2' = [< not, and]



last : LowerTriangular (ctx :: hctx) -> Cmd hctx ctx
last (x :< y) = y

data HEnv : List (Ctx, Ctx) -> Type where
  HNil : HEnv []
  (:::) : Core.Cmd g d -> HEnv gds -> HEnv ((g, d) :: gds)

lookup : Elem (g, d) hctx -> HEnv hctx -> Core.Cmd g d
lookup Here (x ::: y) = x
lookup (There x) (y ::: z) = lookup x z

convn : HEnv hctx -> Cmd hctx (g, d) -> Cmd g d
convn env (C x y) = ?conv1_rhs_0
convn env (Var2 x) = lookup x env

conv : LowerTriangular hctx -> HEnv hctx
conv [<] = HNil
conv (x :< w)  = let henv = conv x in
  convn henv w ::: conv x

conv' : LowerTriangular (ctx :: hctx) -> Cmd (fst ctx) (snd ctx)
conv' (env :< cmd) = convn (conv env) cmd


reduce : Cmd ctx2 (g, d) -> All (Cmd ctx2) ctx2 -> Run (Cmd ctx2 (g, d))
reduce (Var2 el) env = Ok $ indexAll el env
reduce _ _ = Stop
