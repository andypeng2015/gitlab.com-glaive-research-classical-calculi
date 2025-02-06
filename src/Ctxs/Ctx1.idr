module Ctxs.Ctx1
import Decidable.Equality
import Data.Vect
import Data.List.Quantifiers

import Ctxs.SubList
%hide Data.List1.infixr.(:::)

infixr 5 ++!

export infixr 8 :::
public export
data Ctx1 : (a : Type) -> List a -> Type where
  Nil : Ctx1 a []
  (::) : a -> Ctx1 a g -> Ctx1 a g
  (:::) : (k : a) -> Ctx1 a g -> Ctx1 a (k :: g)

--Ctx : Type
--Ctx = List String
--
--data Ty : (Ctx, Ctx) -> Type where
--
--NamedCtxs : (ctxs : List (Ctx, Ctx)) -> Type
--NamedCtxs ctxs = (Ctx, All Ty ctxs)

public export
(++) : Ctx1 a ns -> Ctx1 a ns -> Ctx1 a ns
(++) [] c2 = c2
(++) (x :: y) c2 = x :: y ++ c2
(++) (k ::: x) c2 = k ::: x ++ c2

public export
(++!) : List a -> Ctx1 a ns -> Ctx1 a ns
(++!) [] ctx = ctx
(++!) (x :: xs) ctx = x :: xs ++! ctx

public export
addV : Vect ns String -> Ctx1 String n -> Ctx1 String n
addV [] x = x
addV (y :: xs) x = y :: addV xs x

export partial
(Show a) => Show (Ctx1 a bs) where
  showPrec d [] = "[]"
  showPrec d (x :: y) = show x ++ " :: " ++ showPrec d y
  showPrec d (k ::: x) = show k ++ " ::: " ++ showPrec d x

public export
data Elem1 : a -> Ctx1 a ks -> Type where
  Here   : Elem1 a (a::ks)
  There  : Elem1 a ks -> Elem1 a (k::ks)
  ThereK : Elem1 a ks -> Elem1 a (k:::ks)

public export
isElem1 : DecEq a => (x : a) -> (xs : Ctx1 a ns) -> Maybe (Elem1 x xs)
isElem1 x [] = Nothing
isElem1 x (y :: z) with (decEq x y)
  isElem1 x (x :: z) | (Yes Refl) = Just $ Here
  isElem1 x (y :: z) | (No contra) = do
    el <- isElem1 x z
    pure (There el)
isElem1 x (el ::: y) = do
  x' <- isElem1 x y
  pure (ThereK x')

public export
data IsSubCtx1 : {as, bs : List a} -> IsSubList as bs -> Ctx1 a as -> Ctx1 a bs -> Type where
  Id    :                        IsSubCtx1         Id  l             l
  Cons  : IsSubCtx1 s    l  m -> IsSubCtx1        s  l          (a:: m)
  ConsK : IsSubCtx1 s    l  m -> IsSubCtx1        (ConsR s)  l  (a ::: m)

public export
actsK : IsSubCtx1 sub dl d -> Elem1 a dl -> Elem1 a d
actsK Id el = el
actsK (Cons x) el = There $ actsK x el
actsK (ConsK x) el = ThereK $ actsK x el
