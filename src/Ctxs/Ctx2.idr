import Data.List.Quantifiers


data Kind : Type where
  Set : Kind

data Ty : List Kind -> Kind -> Type where
  One : Ty g Set

data Ctx : List Kind -> Type where
  Nil   : Ctx []
  (::)  : Ty g k -> Ctx g -> Ctx g
  (:::) : (k : Kind) -> Ctx g -> Ctx (k :: g)

--data Ctx1 : (a : Type) -> List a -> Type where
--  Nil : Ctx1 a []
--  (::) : a -> Ctx1 a g -> Ctx1 a g
--  (:::) : (k : a) -> Ctx1 a g -> Ctx1 a (k :: g)

data Elem : (ks : List Kind) -> Ctx ks -> Ty ks n -> Type where
  Here  :                     Elem ks (x :: xs) x
  There : Elem ks xs x     -> Elem ks (y :: xs) x
  SK    : Elem ks xs el    -> Elem (a :: ks) (a ::: xs) (?wk el)
