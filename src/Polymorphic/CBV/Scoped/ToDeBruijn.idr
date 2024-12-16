module Polymorphic.CBV.Scoped.ToDeBruijn

import Polymorphic.CBV.Scoped.Term as Scoped
import Polymorphic.CBV.Scoped.Ty as Scoped 
import Polymorphic.CBV.Scoped.Raw as Raw 

import Polymorphic.CBV.Scoped.Named as Named

import Ctxs.KNat 
import Ctxs.KFin
import Polymorphic.Ty
import Polymorphic.Ctx
import Data.List.Elem 
import Data.Fin 

public export
klength : KList Name s -> KNat (length s) 
klength [] = Z 
klength (x :: y)   = S $ klength y 
klength (el ::: x) = K $ klength x

public export
elemToFin : Elem s as -> Fin (length as)
elemToFin Here = FZ
elemToFin (There x) = FS $ elemToFin x 

public export
convTy : Named.Ty as bs -> Scoped.Ty (length as) (length bs)
convTy (TVar s x) = TVar $ elemToFin x 
convTy Zero       = Zero
convTy One        = One
convTy (x ~> y)   = convTy x ~> convTy y
convTy (x + y)    = convTy x + convTy y
convTy (Ten x y)  = convTy x `Ten` convTy y
convTy (Fix s x)  = Fix $ convTy x
convTy (Exists s x) = Exists $ convTy x

public export
convKElem : KElem s d -> KFin (klength d)
convKElem KHere = FZ
convKElem (KThere x) = FS $ convKElem x
convKElem (KConsK x) = SK $ convKElem x

mutual 
  public export
  convert : Named.Cmd as g bs d -> Scoped.Cmd (length as) (klength g) (length bs) (klength d)
  convert (C x y) = C (convertTerm x) (convertCoTerm y)
  convert (Let s ty v c)    = Let (convTy ty) (convertValue v) (convert c)
  convert (LetRec s ty v c) = LetRec (convTy ty) (convertValue v) (convert c)

  public export
  convertTerm : Named.Term as g bs d -> Scoped.Term (length as) (klength g) (length bs) (klength d)
  convertTerm (Val x) = Val $ convertValue x 
  convertTerm (Mu a a' x) = Mu (convTy a') (convert x)

  public export
  convertValue  : Named.Value as g bs d  -> Scoped.Value  (length as) (klength g) (length bs) (klength d)
  convertValue (Var a prf)       = Var $ convKElem prf
  convertValue (Lam a a' b b' x) = Lam (convTy a') (convTy b') (convert x)
  convertValue (Pack a x)        = Pack (convTy a) (convertValue x)
  convertValue (In x)            = In $ convertValue x 
  convertValue (Inl x)           = Inl $ convertValue x 
  convertValue (Inr x)           = Inr $ convertValue x 
  convertValue Triv = Triv 
  convertValue (Pair x y) = Pair (convertValue x) (convertValue y)
  convertValue (FixV s ty v) = FixV (convTy ty) (convert v)

  public export
  convertCoTerm : Named.CoTerm as g bs d -> Scoped.CoTerm (length as) (klength g) (length bs) (klength d)
  convertCoTerm (CoVar s prf) = CoVar $ convKElem prf
  convertCoTerm (Unpack k a f x)     = ?what_0 
  convertCoTerm (Out ty f x)         = Out ?a (convert x) 
  convertCoTerm (Mut a a' x)         = Mut (convTy a') (convert x) 
  convertCoTerm (AppC x y)           = AppC (convertValue x) (convertCoTerm y) 
  convertCoTerm (MatP a a' b b' x)   = MatP (convTy a') (convTy b') (convert x) 
  convertCoTerm (MatS a a' b b' x y) = MatS (convTy a') (convTy b') (convert x) (convert y)
  convertCoTerm Empty = Empty 
