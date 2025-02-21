module ExpSubst.Simple.SnocVect

public export
data SnocVect : Nat -> Type -> Type where
  Lin : SnocVect 0 a
  (:<) : SnocVect n a -> a -> SnocVect (S n) a