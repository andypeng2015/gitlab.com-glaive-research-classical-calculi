module ExpSubst.Simple.SnocVect

public export
data SnocVect : Nat -> Type -> Type where
  Lin : SnocVect 0 a
  (:<) : SnocVect n a -> a -> SnocVect (S n) a


public export
(++) : SnocVect n a -> SnocVect m a -> SnocVect (n + m) a
(++) [<] y = y
(++) (x :< z) y = x :< z ++ y
