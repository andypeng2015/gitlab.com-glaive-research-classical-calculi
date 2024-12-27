module ExpSubst.Polymorphic.CBV.Pipeline.Tests

import ExpSubst.Polymorphic.CBV.Term 
import ExpSubst.Polymorphic.CBV.Ty 
import ExpSubst.Polymorphic.CBV.Raw as Raw
import Ctxs.Ctx1 

import ExpSubst.Polymorphic.CBV.Pipeline.Run
import ExpSubst.Polymorphic.CBV.Pipeline.Parser.Term

%hide Data.List1.infixr.(:::)

public export
BOOL : Ty
BOOL = One + One

public export
False : Value 
False = Inl Triv

public export
True : Value 
True = Inr Triv

Maybe : Ty 
Maybe = One + "a" 

NAT : Ty
NAT = Fix "a" (One + "a")

{- 
id : (x : a) :- (o : a) 
  x =: o 
-}

id : Cmd 
id = C "x" "o"

idTest1 : SigCmd 
idTest1 = SC ["a"] ["a"] ("a" ::: []) ("o"::"a":::[]) 
  (Let ("x", "a") True id)

{-
swap* : (t : a * b) :- (t : b * a)
  x =: split (l : a) (r : b)
    (r * l) =: o
-}

swapTen : Cmd
swapTen = C "x"
  (Split ("l", "a") ("r", "b") 
      (C (Val (Pair "r" "l")) "o"))

swapTenTest : SigCmd 
swapTenTest = 
  SC ["a", "b"] ["a", "b"] ("a" ::: "b" ::: []) ("o"::"a":::"b":::[]) 
    (Let ("x", Ten BOOL One) (Pair (Inl Triv) Triv) swapTen)

{-
fst : (i : a * b) :- (o : a)
  i =: split (l : a) (r : b)
    l =: o
-}

fst : Cmd 
fst = C "i" (Split ("l", "a") ("r", "b") (C "l" "o"))

{-
snd : (i : a * b) :- (o : a)
  i =: split (l : a) (r : b)
    r =: o
-}

snd : Cmd 
snd = C "i" (Split ("l", "a") ("r", "b") (C "r" "o"))

fstTest : SigCmd 
fstTest = SC ["a", "b"] ["a", "b"] ("a" ::: "b" ::: []) ("o"::"a":::"b":::[])  $ 
  Let ("i", Ten BOOL One) (Pair True Triv) fst

sndTest : SigCmd 
sndTest = SC ["a", "b"] ["a", "b"] ("a" ::: "b" ::: []) ("o"::"a":::"b":::[]) $ 
  Let ("i", Ten BOOL One) (Pair True Triv) snd

{-
swap+ : (s : a + b) := (s : b + a)
  s := case 
    (l : a) => 
      Right l =: o
    (r : b) => 
      Left r := o
-}

swapSum : Cmd 
swapSum = C "s" (Case ("l", "a") ("r", "b") 
  (C (Val $ Inr "l") "o") (C (Val $ Inl "r") "o"))

swapSumTest : SigCmd 
swapSumTest = SC ["a", "b"] ["a", "b"] ("a" ::: "b" ::: []) ("o"::"a":::"b":::[])  $ 
  Let ("s", BOOL + One) (Inr Triv) swapSum

{-
sumOut : (s : a + b) := (o1 : a), (o2 : b)
  s =: case 
    (l : a) =>
      l =: o1
    (r : b) =>
      r =: o2
-}

outSum : Cmd 
outSum = C "s" (Case ("l", "a") ("r", "b") 
  (C "l" "o1") (C "r" "o2"))

outSumTest : SigCmd 
outSumTest = SC ["a", "b"] ["a", "b"] ("a" ::: "b" ::: []) ("o1"::"o2"::"a":::"b":::[])  $ 
  Let ("s", BOOL + One) (Inl Triv) outSum

{-
delete : (a : t) := (u : 1)
  Triv =: u
-}

delete : Cmd 
delete = C (Val Triv) "u"

deleteTest : SigCmd 
deleteTest = SC ["t"] [] ("a"::"t":::[]) ("u"::[]) $ 
  Let ("a", BOOL) (Inl Triv) delete 

{-
apply : (f : a ~> b), (arg : a) := (out : b)
  f =: app arg out
-}

--app : {a, b : Ty} -> Cmd (Imp a b :: a :: Nil) [b] 
--app = C (Val $ Var Here) (AppC (Var (There Here)) (CoVar Here))

apply : Cmd 
apply = C "f" (AppC "arg" "out")

applyTest : SigCmd 
applyTest = SC ["a", "b"] ["b"] ("f" :: "a" ::: "b" ::: []) ("out"::"b":::[]) $ 
  Let2 ("f", "a" ~> One) ("arg", BOOL) (Lam ("a", BOOL) ("u", One) delete) False apply 

{-
copy : (v : a) := (o : a * a)
  (a * a) =: o 
-}

copy : Cmd 
copy = C (Val $ Pair "v" "v") "o"

copyTest : SigCmd 

-- TODO:

-- try making it more generic
--ifte : Cmd [BOOL] [NAT]
--ifte = 
--  C 
--    (Val $ Var Here)
--    (MatS 
--      (C (Val Zero) (CoVar Here))
--      (C (Val (Succ Zero)) (CoVar Here)))

--head : Cmd [LIST] [Maybe NAT]
--head = C 
--  (Val $ Var Here)
--  (CaseList 
--    (C (Val $ Inl {y = One} Triv) (CoVar Here)) 
--    (C (Val $ Inr {x = NAT} $ Var Here) (CoVar $ Here)))

{-

outr : CoTerm g (Sum a b) d -> CoTerm g b d
  outr e = Mut $ C (Inr $ Var) e

how to do outr internally, rather than using a meta-level -> ?
 
mapMaybe : (f : a ~> b), (m : Maybe a) := (m : Maybe b)
  m =: case 
    (nil : One) =>
      Inl nil =: m
    (just : a)
      f =: app just (Mu~ v (Inr v =: m) v
                    ^use outr

-}

-- mapMaybe : {a, b : Ty} -> Cmd (Imp a b :: Sum One a :: Nil) [Sum One b]  
-- mapMaybe = C (Val $ Var $ There Here) 
--   (MatS 
--     (C (Val $ Inl $ Var Here) (CoVar Here)) 
--     (C (Val $ Var $ There Here) (AppC (Var Here) 
--       (Mut (C (Val $ Inr $ Var Here) (CoVar Here))))))

{-
maybeElim : {a, b : Ty n} -> Cmd [] [b] -> Cmd [a] [b] -> Cmd [Maybe a] [b] 
maybeElim nothing just = 
  (C (Val $ Var Here) 
    (MatS 
      (nothing) 
      (Comp just idCmd ))) 

 -}
-- query :: (a -> Bool) -> a -> Sum a a
-- 6.7, basic folds using combinators: https://ora.ox.ac.uk/objects/uuid:b5f1f9cd-5780-4e87-8563-3867ee5cbcbc/files/ma067f1359a0cda7c6c8b880842789625
-- more catas: https://citeseerx.ist.psu.edu/document?repid=rep1&type=pdf&doi=add03bafcf6645686c1a94db1e9964711185ba48

mapMaybe : Cmd 
mapMaybe = 
  C "m" 
    (Case ("nil", One) ("just", "a") 
      (C (Val (Inl "nil")) "m") 
      ?c2)
  --(AppC "arg" "out")


-- more funcs: Program Fusion with Paramorphisms

{-
merge : (br : a + a) := (v : a)

TODO:
  Lam
  In
  Pack

-}
merge : Cmd 
merge = C "br" (Case ("l", "a") ("r", "a") ?x ?o)

mergeTest : SigCmd 

{-
bimap* : (l : a ~> b), (r : c ~> d), (t : a * c) =: (t : b * d)

-}

--join : {n : Nat} -> {a, b, c : Ty n} -> Cmd [E a] [E c] -> Cmd [E b] [E c] -> Cmd [E (Sum a b)] [E c]
--join l r = C {prf = Id, prf1 = ConsR Id} (Val $ Var Here) (MatS l r)

-- comp : Cmd a b -> Cmd b c -> Cmd a c 

-- fork : (△) :: (a ‘k‘ c) → (a ‘k‘ d) → (a ‘k‘ (c × d))
{-
exl ◦ fork (f , g) = f
exr ◦ fork (f , g) = g

Any pair-forming function is a fork
  any pair-forming h (that is, h :: A → B × C),
    fork (exl ◦ h, exr ◦ h) = h

identity function is a fork
  fork (exl, exr) = id


Here is a law relating products and coproducts, a bridge between the everyday
world and the looking-glass world:
(f ** g) ++ (h ** j ) = (f ++ h) ** (g ++ j )
-}
{-
curry :: ((a × b) ‘k‘ c) → (a ‘k‘ (b ⇒ c))
  curry f = λa b → f (a, b)

uncurry :: (a ‘k‘ (b ⇒ c)) → ((a × b) ‘k‘ c)
  uncurry g = λ(a, b) → f a b
-}

--bimapTen : Cmd 
--bimapTen = C 

{-
filter :: (a -> Bool) -> [a] -> [a]
filter p [] = []
filter p (a:as) = if p a then a : filter p as else filter p as
-}
{-

curry : Term g (Imp (Prod a b) c) d -> Term g (Imp a (Imp b c)) d
curry t = Lam $ Lam $ Mu $ C (shiftTerm t) (AppC (Pair (Var $ There Here) (Var Here)) (CoVar Here))

uncurry : Term g (Imp a (Imp b c)) d -> Term g (Imp (Prod a b) c) d
uncurry t = Lam $ Mu $ C (shiftTerm t) (AppC (fst $ Var Here) (AppC (snd $ Var Here) (CoVar Here)))

outl : CoTerm g (Sum a b) d -> CoTerm g a d
outl e = Mut $ C (Inl $ Var Here) (shiftCoTerm e)

outr : CoTerm g (Sum a b) d -> CoTerm g b d
outr e = Mut $ C (Inr $ Var Here) (shiftCoTerm e)

-}

natZ : Value  
natZ = In $ Inl Triv 

public export
natS : Value -> Value
natS v = In $ Inr v 

public export
nat3 : Value
nat3 = natS $ natS $ natS natZ 

public export
nil : Value 
nil = In $ Inl Triv

public export
-- BOOL List
cons : Value -> Value -> Value 
cons a list = In $ Inr (Pair a list) 

{-


-- i : Bool |- o : Bool
not : Cmd 
not = C "i" (MatS "l" One "r" One (C (Val True) "o") (C (Val False) "o"))

-- o : Bool = False = Inr Triv
notTrue : Test 
notTrue = T [] ["o"] 
  (Let "i" BOOL True not)

-- o : Bool = False = Inl Triv
notFalse : Test 
notFalse = T [] ["o"] 
  (Let "i" BOOL False not)

{-
ImpL : {a, b : Ty n} -> Cmd (b::g) d -> Cmd g (a::d) ->  Cmd (Imp a b::g)  d
ImpL c1 c2 = 
  C 
    (Val $ Var Here) 
    (AppC ( Mu $ c2) (Mut c1)) 

ImpR : {a, b : Ty n} -> Cmd (a::g) (b::d) -> Cmd g (Imp a b :: d)
ImpR c =
  C (shiftTerm $ Val $ Lam c) (CoVar Here)

--Fix : {a : Ty n} -> Cmd (a::g) (a::d) -> Cmd g (a::d) 
Fix : Cmd -> Cmd 
Fix c = C (Val $ FixV ("c", ?a) c) (CoVar "out")
Prelude> fix (\rec n -> if n == 0 then 1 else n * rec (n-1)) 5
120

fix (\rec f l -> if null l then [] else f (head l) : rec f (tail l)) (+1) [1..3]
[2,3,4]

-}