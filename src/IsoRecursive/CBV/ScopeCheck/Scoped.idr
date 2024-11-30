module IsoRecursive.CBV.ScopeCheck.Scoped

import Data.List.Elem
import Data.Vect 
import Decidable.Equality

import Ctxs.RelevantVect
import IsoRecursive.CBV.Parse.Raw
import IsoRecursive.CBV.Ty

public export
Names : Type
Names = List Name 

-- Well-scoped Syntax 
mutual
  public export
  data Cmd : Names -> Names -> Type where 
    C : Term g d -> CoTerm g d -> Cmd g d

  public export
  data Term : Names -> Names -> Type where
    Val  : Value g d -> Term g d
    Mu   : (s : Name) -> Cmd g (s::d) -> Term g d

  public export
  data Value : Names -> Names -> Type where
    Var  : (s : Name) -> Elem s g -> Value g d
    Pair : Value g d -> Value g d -> Value g d
    Lam  : (a, b : Name) -> Cmd (a::g) (b::d) -> Value g d
    Inl : Value g d-> Value g d
    Inr : Value g d-> Value g d
    FixV : (a : Name) -> Cmd (a::g) (a::d) -> Value g d
    Triv : Value g d
    In : Value g d -> Value g d

  public export
  data CoTerm : Names -> Names -> Type where
    CoVar : (s : Name) -> Elem s d -> CoTerm g d
    Empty : CoTerm g d
    Mut   : (s : Name) -> Cmd (s::g) d -> CoTerm g d
    MatP : (l, r : Name) -> Cmd (l::r::g) d -> CoTerm g d 
    MatS : (l, r : Name) -> Cmd (l::g) d -> Cmd (r::g) d -> CoTerm g d
    AppC  : Value g d -> CoTerm g d -> CoTerm g d
--    Out' : (v : Name) -> {n : Nat} -> (ty : Ty (S n)) -> Cmd (v::g) d -> CoTerm g d
    Out : CoTerm g d -> CoTerm g d

prjl : Cmd ["a"] ["o"] 
prjl = 
  C 
    (Val $ Var "a" Here) 
    (MatP "l" "r" $ 
      C (Val $ Var "l" Here) (CoVar "o" Here))

mutual
  public export
  checkCmd : Cmd -> (g : Names) -> (d : Names) 
          -> Maybe (Cmd g d)
  checkCmd (C t m) g d = do 
    t' <- checkTerm t g d 
    m' <- checkCoTerm m g d  
    pure (C t' m') 

  public export
  checkTerm : Term -> (g : Names) -> (d : Names) 
          -> Maybe (Term g d)
  checkTerm (Val v) g d = do
    v' <- checkValue v g d 
    pure (Val v')
  checkTerm (Mu str x) g d = ?as_1 

  public export
  checkValue : Value -> (g : Names) -> (d : Names) 
          -> Maybe (Value g d)
  checkValue (Var str) g d  = case isElem str g of 
    (Yes prf) => Just $ Var str prf  
    (No contra) => Nothing   
  checkValue (Pair x y) g d  = ?bs_1 
  checkValue (Inl x) g d     = ?bs_2 
  checkValue (Inr x) g d     = ?bs_3 
  checkValue (Lam a b x) g d = ?bs_4 
  checkValue (FixV a x) g d  = ?bs_5 
  checkValue Triv g d        = ?bs_6 
  checkValue (In x) g d      = ?bs_7 

  public export
  checkCoTerm : CoTerm -> (g : Names) -> (d : Names) 
          -> Maybe (CoTerm g d)
  checkCoTerm (CoVar str) g d = case isElem str d of 
    (Yes prf) => Just $ CoVar str prf  
    (No contra) => Nothing    
  checkCoTerm Empty g d     = ?whats_1 
  checkCoTerm (Mut a x) g d = ?whats_2 
  checkCoTerm (MatP v1 v2 c) g d = do 
    c' <- checkCmd c (v1::v2::g) d 
    pure (MatP v1 v2 c') 
  checkCoTerm (MatS v1 v2 c1 c2) g d = do 
    c1' <- checkCmd c1 (v1::g) d 
    c2' <- checkCmd c2 (v2::g) d 
    pure (MatS v1 v2 c1' c2')  
  checkCoTerm (AppC x y) g d = ?whats_5 
  checkCoTerm (Out ty cmd) g d = ?checkCoTerm_missing_case_1

-- (a |- b) -> (a |- c) -> (a + b |- c)
public export
merge : Cmd -> Cmd -> Cmd 
merge l r = 
  C ("sum a b") (MatS "a" "b" l r)

public export
chkMerge : Cmd 
chkMerge = merge cmd1 cmd2 where 
  cmd1 : Cmd 
  cmd1 = C "a" "c"
  cmd2 : Cmd 
  cmd2 = C "b" "c"
