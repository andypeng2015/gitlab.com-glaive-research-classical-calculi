module Polymorphic.CBV.Scoped.Named
import Ctxs.KNat
import Polymorphic.CBV.Scoped.Raw as Raw
import Data.List.Elem 
import Decidable.Equality

import Data.List.Elem 
%hide Data.List1.infixr.(:::)

public export
Names : Type
Names = List Name 
export infixr 3 ::: 

public export
data KList : {b : Type} -> a -> List b -> Type where 
  Nil : KList a [] 
  (::) : a -> KList a ls -> KList a ls 
  (:::) : (el : b) -> KList a bs -> KList a (el::bs)

public export
data KElem : a -> KList a ks -> Type where 
  KHere   : KElem a (a :: as)
  KThere  : KElem a as -> KElem a (b :: as)
  KConsK  : KElem a as -> KElem a (b ::: as)

public export
data Ty : List Name -> List Name -> Type where 
  TVar : (s : Name) -> Elem s g -> Ty g d
  Zero : Ty g d
  One  : Ty g d
  (~>) : Ty g d -> Ty g d -> Ty g d
  (+)  : Ty g d -> Ty g d -> Ty g d
  Ten  : Ty g d -> Ty g d -> Ty g d

  Fix : (s : Name) -> Ty (s::g) d -> Ty g d
  Exists : (s : Name) -> Ty (s::g) d -> Ty g d
--  Forall : Ty (s::g) d -> Ty g d

mutual
  public export
  data Cmd : (a : List Name) -> (g : KList Name a) 
          -> (b : List Name) -> (d : KList Name b) -> Type where 
    C : Term a g b d -> CoTerm a g b d -> Cmd a g b d 
    Let : (s : Name) -> (ty : Ty a b) -> Value a g b d -> Cmd a (s :: g) b d -> Cmd a g b d
    LetRec : (s : Name) -> (ty : Ty a b) -> Value a (s :: g) b d -> Cmd a (s :: g) b d -> Cmd a g b d

  public export
  data Term : (a : List Name) -> (g : KList Name a) 
      -> (b : List Name) -> (d : KList Name b) -> Type where 
    Val  : Value n g m d -> Term n g m d
    Mu   : (a : Name) -> (a' : Ty n m) -> Cmd n g m (a :: d) -> Term n g m d

  public export
  data Value : (a : List Name) -> (g : KList Name a) 
      -> (b : List Name) -> (d : KList Name b) -> Type where 
    Var  : (a : Name) -> KElem {ks=as} a g -> Value as g bs d
    Lam  : (a : Name) -> (a' : Ty n m) -> (b : Name) -> (b' : Ty n m) 
        -> Cmd n (a :: g) m (b :: d) -> Value n g m d
    Pack : (a : Ty n m) -> Value n g m d  -> Value n g m d
    In  : Value n g m d -> Value n g m d
    Inl : Value n g m d -> Value n g m d
    Inr : Value n g m d -> Value n g m d
    Triv : Value n g m d
    Pair : Value n g m d -> Value n g m d -> Value n g m d
    FixV : (s : Name) -> (a : Ty n m) -> Cmd n (s :: g) m (s :: d) -> Value n g m d

  public export
  data CoTerm : (a : List Name) -> (g : KList Name a) 
          -> (b : List Name) -> (d : KList Name b) -> Type where
    CoVar  : (a : Name) -> KElem {ks=bs} a d -> CoTerm as g bs d

    Unpack : (k : Name) -> (a : Name) -> (f : Ty (k :: n) m) 
          -> Cmd (k :: as) (a :: (k ::: g)) bs d -> CoTerm as g bs d 
--    Out : (ty : Name) -> (f : Ty (k :: n) m) -> Cmd n (ty :: g) m d -> CoTerm n g m d
    
    Out : (ty : Name) -> (f : Ty n m) -> Cmd n (ty :: g) m d -> CoTerm n g m d
    Mut   : (a: Name) -> (a' : Ty n m) -> Cmd n (a :: g) m d -> CoTerm n g m d
    AppC  : Value n g m d -> CoTerm n g m d -> CoTerm n g m d
    MatP  : (a : Name) -> (a' : Ty n m) -> (b : Name) -> (b' : Ty n m) 
          -> Cmd n (a :: b :: g) m d -> CoTerm n g m d
    MatS  : (a : Name) -> (a' : Ty n m) -> (b : Name) -> (b' : Ty n m) 
          -> Cmd n (a :: g) m d -> Cmd n (b :: g) m d -> CoTerm n g m d
    Empty : CoTerm n g m d

public export
checkTy : Raw.Ty -> (a, b : Names) -> Either String (Ty a b)
checkTy (TVar str) a b = case isElem str a of 
  (Yes prf) => Right $ TVar str prf 
  (No contra) => Left $ "Type Variable " ++ str ++ " not found"
checkTy Zero a b = Right Zero
checkTy One a b = Right One
checkTy (x ~> y) a b = do 
  x' <- checkTy x a b 
  y' <- checkTy y a b 
  pure (x' ~> y')
checkTy (x + y) a b = do 
  x' <- checkTy x a b 
  y' <- checkTy y a b 
  pure (x' + y')
checkTy (Ten x y) a b = do 
  x' <- checkTy x a b 
  y' <- checkTy y a b 
  pure (x' `Ten` y')
checkTy (Fix s x) a b = do 
  x' <- checkTy x (s::a) b 
  pure (Fix s x')
checkTy (Exists s x) a b = do 
  x' <- checkTy x (s::a) b 
  pure (Exists s x')

public export
isKElem : DecEq a => (x : a) -> (xs : KList a ns) -> Maybe (KElem x xs)
isKElem x [] = Nothing
isKElem x (y :: z) with (decEq x y)
  isKElem x (x :: z) | (Yes Refl) = Just $ KHere 
  isKElem x (y :: z) | (No contra) = do 
    el <- isKElem x z
    pure (KThere el)
isKElem x (el ::: y) = do 
  x' <- isKElem x y 
  pure (KConsK x')

-- TODO: do isKElem for the SubList version
--- check conversion fromRaw and toScoped for SubList
-- TODO: Fix and LetRec

{-
  Let : {a : Ty} -> Value g a d -> Cmd (a::g) d -> Cmd g d
  LetRec : {a : Ty} -> Value (a::g) a d -> Cmd (a::g) d -> Cmd g d
  FixV : Value (a::g) a d -> Value g a d

rec len.
 λ l. case l of inl xl ⇒ inl () | inr xr ⇒ inr (len (snd xr ))
-}

mutual 
  public export
  checkCmd : Raw.Cmd -> (a, b : Names) -> (g : KList Name a) -> (d : KList Name b) -> Either String (Cmd a g b d)
  checkCmd (C x y) a b g d = do 
    x' <- checkTerm   x a b g d 
    y' <- checkCoTerm y a b g d
    pure (C x' y') 
  checkCmd (Let s ty v c) a b g d = do 
    ty' <- checkTy ty a b 
    v' <- checkValue v a b g d 
    c' <- checkCmd   c a b (s::g) d
    pure (Let s ty' v' c') 
  checkCmd (LetRec s ty v c) a b g d =  do 
    ty' <- checkTy ty a b 
    v' <- checkValue v a b (s::g) d 
    c' <- checkCmd   c a b (s::g) d
    pure (LetRec s ty' v' c') 
  checkTerm : Raw.Term -> (a, b : Names) -> (g : KList Name a) -> (d : KList Name b) ->  Either String (Term a g b d)
  checkTerm (Val x) a b g d = do 
    x' <- checkValue x a b g d
    pure (Val x')
  checkTerm (Mu s ty c) a b g d = do 
  ty' <- checkTy ty a b 
  c' <- checkCmd c a b g (s::d) 
  pure (Mu s ty' c')

  public export
  checkValue : Raw.Value -> (a, b : Names) -> (g : KList Name a) -> (d : KList Name b) -> Either String (Value a g b d)
  checkValue (Var x) a b g d    = case isKElem x g of 
    (Just prf) => Right $ Var x prf
    Nothing => Left $ "Variable " ++ x ++ " not found"
  checkValue (Pair x y) a b g d = do 
    x' <- checkValue x a b g d  
    y' <- checkValue y a b g d 
    pure (Pair x' y') 
  checkValue (Inl x)          a b g d = do 
    x' <- checkValue x a b g d 
    pure (Inl x')
  checkValue (Inr x)          a b g d = do 
    x' <- checkValue x a b g d 
    pure (Inr x')
  checkValue Triv             a b g d = Right Triv
  checkValue (In x)           a b g d = do 
    x' <- checkValue x a b g d 
    pure (In x')
  checkValue (Lam x a' y b' z) a b g d = do 
    x' <- checkTy a' a b 
    y' <- checkTy b' a b 
    z' <- checkCmd z a b (x :: g) (y :: d)
    pure (Lam x x' y y' z')
  checkValue (FixV s ty c)     a b g d = do 
    ty' <- checkTy ty a b 
    c' <- checkCmd  c a b (s::g) (s::d)
    pure (FixV s ty' c')
  checkValue (Pack x y)        a b g d 
    = ?checkValue_rhs_8
  
  public export
  checkCoTerm : Raw.CoTerm -> (a, b : Names) -> (g : KList Name a) -> (d : KList Name b) ->  Either String (CoTerm a g b d)
  checkCoTerm (CoVar x)            a b g d = case isKElem x d of 
    (Just prf) => Right $ CoVar x prf
    Nothing => Left $ "CoVariable " ++ x ++ " not found"
  checkCoTerm Empty                a b g d = Right Empty 
  checkCoTerm (Mut s ty c)         a b g d = do 
    ty' <- checkTy ty a b 
    c' <- checkCmd c a b (s :: g) d 
    pure (Mut s ty' c')
  checkCoTerm (MatP x a' y b' z) a b g d = do 
    x' <- checkTy a' a b 
    y' <- checkTy b' a b 
    z' <- checkCmd z a b (x :: y :: g) d
    pure (MatP x x' y y' z')
  checkCoTerm (MatS x a' y b' z w) a b g d = do 
    x' <- checkTy a' a b 
    y' <- checkTy b' a b 
    z' <- checkCmd z a b (x :: g) d
    w' <- checkCmd w a b (y :: g) d
    pure (MatS x x' y y' z' w')
  checkCoTerm (AppC x y) a b g d = do 
    z' <- checkValue x a b g d
    w' <- checkCoTerm y a b g d
    pure (AppC z' w')
  checkCoTerm (Out x ty z)  a b g d = do 
    ty' <- checkTy ty a b 
    z' <- checkCmd z a b (x :: g) d
    pure (Out x ty' z')
  checkCoTerm (Unpack n ty y) a b g d = do 
    ty' <- checkTy ty a b 
    pure (Unpack n  ?ax ?xx ?ys)
