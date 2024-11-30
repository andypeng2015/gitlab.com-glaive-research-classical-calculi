module Simple.CBV.TypeCheck.Derivation

import Simple.CBV.Ty 
import Simple.CBV.ScopeCheck.Scoped
import Ctxs.RelevantVect

import Data.List.Elem
import Decidable.Equality 
import Simple.CBV.Parse.Raw
import Ctxs.Map

-- A derivation context is a partial mapping from strings to types
public export
Ctx : List Name -> List (Maybe Ty) -> Type 
Ctx = Map String Ty  

mutual
  public export
  data DerivCmd : (g : Ctx gs gtys) -> (d : Ctx ds dtys) -> Cmd gs ds -> Type where 
    C :  {g1 : Ctx gs gtys} -> {g2 : Ctx gs gtys'} -> {g : Ctx gs gtys''} 
      -> {d1 : Ctx ds dtys} -> {d2 : Ctx ds dtys'} -> {d : Ctx ds dtys''} 
      -> Union gs g1 g2 g -> Union ds d1 d2 d 
      -> DerivTerm g1 d1 term ty -> DerivCoTerm g2 d2 coterm ty 
      -> DerivCmd g d (C term coterm)  

  public export
  data DerivTerm : (g : Ctx gs gtys) -> (d : Ctx ds dtys) -> Term gs ds -> Ty -> Type where
    Val  : DerivValue g1 d1 val ty ->  DerivTerm g1 d1 (Val val) ty
    Mu   : DerivCmd g (Cons a (Just ta) d) cmd -> DerivTerm g d (Mu a cmd) ta

  public export
  data DerivValue : (g : Ctx gs gtys) -> (d : Ctx ds dtys) -> Value gs ds -> Ty -> Type where
    Pair : {g1 : Ctx gs gtys} -> {g2 : Ctx gs gtys'} -> {g : Ctx gs gtys''} 
       -> {d1 : Ctx ds dtys} -> {d2 : Ctx ds dtys'} -> {d : Ctx ds dtys''} 
       -> Union gs g1 g2 g -> Union ds d1 d2 d 
       -> DerivValue g1 d1 v1 ty1 -> DerivValue g2 d2 v2 ty2 
       -> DerivValue g d (Pair v1 v2) (Ten ty1 ty2)
    Var : {g : Ctx gs gtys} -> (e : Elem s gs) -> (prf : Elem (Just ty) gtys) -> DerivValue g d (Var s e) ty 

  public export
  data DerivCoTerm : (g : Ctx gs gtys) -> (d : Ctx ds dtys) -> CoTerm gs ds -> Ty -> Type where
    CoVar : {d : Ctx ds dtys} -> (prf : Elem (Just ty) dtys) -> (e : Elem s ds) -> DerivCoTerm g d (CoVar s e) ty
    MatP : DerivCmd (Cons vx (Just xty) (Cons vy (Just yty) g)) d cmd -> DerivCoTerm g d (MatP vx vy cmd) (Ten xty yty)
    MatS : {g : Ctx gs gtys''} -> {d : Ctx ds dtys''} -> Union gs g1 g2 g -> Union ds d1 d2 d 
        -> DerivCmd (Cons vx (Just xty) g1) d1 cmd1 -> DerivCmd (Cons vy (Just yty) g2) d2 cmd2 
        -> DerivCoTerm g d (MatS vx vy cmd1 cmd2) (Sum xty yty)
