module IsoRecursive.CBV.TypeCheck.Derivation

import IsoRecursive.CBV.Ty 
import IsoRecursive.CBV.ScopeCheck.Scoped
import IsoRecursive.CBV.Parse.Raw
import IsoRecursive.CBV.Ctx

import Ctxs.RelevantVect

import Data.List.Elem
import Decidable.Equality 
import Ctxs.Map

import Data.List.Quantifiers

-- A derivation context is a partial mapping from strings to types
public export
Ctx : List Name -> List (Maybe Ex) -> Type 
Ctx = Map String Ex  

-- Mostly the same derivations as in Simple/CBV but using an existential wrapper for types
mutual
  public export
  data DerivCmd : (g : Ctx gs gtys) -> (d : Ctx ds dtys) -> Cmd gs ds -> Type where 
    C :  {g1 : Ctx gs gtys} -> {g2 : Ctx gs gtys'} -> {g : Ctx gs gtys''} 
      -> {d1 : Ctx ds dtys} -> {d2 : Ctx ds dtys'} -> {d : Ctx ds dtys''} 
      -> Union gs g1 g2 g -> Union ds d1 d2 d 
      -> DerivTerm g1 d1 term n ty -> DerivCoTerm g2 d2 coterm n ty 
      -> DerivCmd g d (C term coterm)  

  public export
  data DerivTerm : (g : Ctx gs gtys) -> (d : Ctx ds dtys) -> Term gs ds -> (n : Nat) -> Ty n -> Type where
    Val  : DerivValue g1 d1 val n ty ->  DerivTerm g1 d1 (Val val) n ty
    Mu   : DerivCmd g (Cons a (Just (E {n} ta)) d) cmd -> DerivTerm g d (Mu a cmd) n ta

  public export
  data DerivValue : (g : Ctx gs gtys) -> (d : Ctx ds dtys) -> Value gs ds -> (n : Nat) -> Ty n -> Type where
    Pair : {g1 : Ctx gs gtys} -> {g2 : Ctx gs gtys'} -> {g : Ctx gs gtys''} 
       -> {d1 : Ctx ds dtys} -> {d2 : Ctx ds dtys'} -> {d : Ctx ds dtys''} 
       -> Union gs g1 g2 g -> Union ds d1 d2 d 
       -> DerivValue g1 d1 v1 n ty1 -> DerivValue g2 d2 v2 n ty2  
       -> DerivValue g d (Pair v1 v2) n (Ten ty1 ty2) -- TODO: Linear scopes for Ty 
    Var : {g : Ctx gs gtys} -> (e : Elem s gs) -> (prf : Elem (Just (E {n} ty)) gtys) -> DerivValue g d (Var s e) n ty 
    In : {f : Ty (S n)} -> DerivValue g d v n (subst1t f (Fix f)) -> DerivValue g d (In v) n (Fix f)

  public export
  data DerivCoTerm : (g : Ctx gs gtys) -> (d : Ctx ds dtys) -> CoTerm gs ds -> (n : Nat) -> Ty n -> Type where
    CoVar : {d : Ctx ds dtys} -> (prf : Elem (Just (E {n} ty)) dtys) -> (e : Elem s ds) -> DerivCoTerm g d (CoVar s e) n ty
    MatP : DerivCmd (Cons vx (Just (E {n=n} xty)) (Cons vy (Just (E {n=n} yty)) g)) d cmd -> DerivCoTerm g d (MatP vx vy cmd) n (Ten xty yty)
    MatS : {g : Ctx gs gtys''} -> {d : Ctx ds dtys''} -> Union gs g1 g2 g -> Union ds d1 d2 d 
        -> DerivCmd (Cons vx (Just (E {n} xty)) g1) d1 cmd1 -> DerivCmd (Cons vy (Just (E {n} yty)) g2) d2 cmd2 
        -> DerivCoTerm g d (MatS vx vy cmd1 cmd2) n (Sum xty yty)
--    Out   : (f : Ty (S n)) -> DerivCmd (Cons v (Just (E $ (subst1t f (Fix f)))) g) d cmd -> DerivCoTerm g d (Out v f cmd) n (Fix f)
    Out   : (f : Ty (S n)) -> DerivCoTerm g d co n (subst1t f (Fix f)) -> DerivCoTerm g d (Out co) n (Fix f)
    Out'   : DerivCmd (Cons v (Just (E {n=n} $ (subst1t f b))) g) d cmd -> DerivCoTerm g d (Out' v cmd) n (Fix f)
    
--    Iter : Term (subst1t f b :: g) b -> Term g (Mu f) -> Term g b 
--  --  Term g (subst1T f a ~> a) 
