import Polymorphic.CBV.Term
import Ctxs.Thin 
import Ctxs.Thin2 
import Polymorphic.Ty
import Polymorphic.Ctx
import Polymorphic.CBV.Scoped
import Data.List.Elem 

mutual
  public export
  data DerivCmd : {gs, ds : Names} -> (ks : List Kind) -> Ctx ks -> Ctx ks -> Cmd ks gs ds -> Type where
    C : DerivTerm ks g d term ty -> DerivCoTerm ks g d coterm ty -> DerivCmd ks g d (C term coterm)

  public export
  data DerivTerm : (ks : List Kind) -> Ctx ks -> Ctx ks -> Term ks gs ds -> Ty ks k -> Type where 
    Val  : DerivValue ks g d val ty ->  DerivTerm ks g d (Val val) ty
    Mu   : DerivCmd ks g (a::d) cmd -> DerivTerm ks g d (Mu v ?cmd) a

  public export
  data DerivValue : (ks : List Kind) -> Ctx ks -> Ctx ks -> Value ks gs ds ->  Ty ks k -> Type where 
    Var : Elem ks g a -> DerivValue ks g d v ty

    -- substitution in Value
    Pack  : DerivValue ks g d v (subst1 f a)  -> DerivValue ks g d (Pack v) (Exists f)
    In    : DerivValue ks g d v (subst1 f (Fix f)) -> DerivValue ks g d (In v) (Fix f)

  data DerivCoTerm : (ks : List Kind) -> Ctx ks -> Ctx ks -> CoTerm ks gs ds -> Ty ks k -> Type where 
    Unpack  : DerivCmd (k :: ks) (f :: k ::: g) (k ::: d) cmd -> DerivCoTerm ks g d (Unpack n (?x cmd)) (Exists f) 
    Out   : DerivCmd ks (subst1 f (Fix f) :: g) d cmd -> DerivCoTerm ks g d (Out cmd) (Fix f)
