module Simple.CBN.Term

import Data.List.Elem 

export infixr 5 ~>

public export
data Ty = 
    NAT 
  | With Ty Ty 
  | Par Ty Ty 
  | True 
  | False 
  | (~>) Ty Ty 
  | Bot 
  | BOOL 
  | Sub Ty Ty
  | Stream Ty 

public export 
Ctx : Type 
Ctx = List Ty 

mutual 
  public export
  data Cmd : Ctx -> Ctx -> Type where 
    C : Term g a d -> CoTerm g a d -> Cmd g d

  public export
  data Term : Ctx -> Ty -> Ctx -> Type where
    Var  : Elem a g                     -> Term g a d
    Mu   : Cmd g (a::d)                 -> Term g a d
    Lam : Cmd (a::g) (b::d)             -> Term g (a ~> b) d
    MatR : Cmd g (a::d) -> Cmd g (b::d) -> Term g (With a b) d
    MatPar : Cmd g (a::b::d)            -> Term g (Par a b) d
    CApp : Term g a d -> CoTerm g b d   -> Term g (Sub a b) d
    CoCaseStr : Cmd g (a::d) -> Cmd g (Stream a::d) 
            -> Term g (Stream a) d  

  public export
  data CoTerm : Ctx -> Ty -> Ctx -> Type where
    Mut   : Cmd (a::g) d                 -> CoTerm g a d
    CoVal : Stack g a d                  -> CoTerm g a d

  public export
  data Stack : Ctx -> Ty -> Ctx -> Type where
    CoVar  : Elem a d                   -> Stack g a d
    Empty  : Stack g a d
    AppC   : Term g a d -> Stack g b d  -> Stack g (a ~> b) d
    Fst    : Stack g a d                -> Stack g (With a b) d 
    Snd    : Stack g b d                -> Stack g (With a b) d 
    Para   : Stack g a d -> Stack g b d -> Stack g (Par a b) d
    SLam   : Cmd (a::g) (b::d)          -> Stack g (Sub a b) d
    Hd : Stack g a d -> Stack g (Stream a) d 
    Tail : Stack g (Stream a) d -> Stack g (Stream a) d 

public export
data Thin : Ctx -> Ctx -> Type where 
  Stop : Thin [] []
  Drop : Thin g d -> Thin (a :: g) d
  Keep : Thin g d -> Thin (a :: g) (a :: d)

public export
data Env : Ctx -> Ctx -> Ctx -> Type where 
  Nil  : Env g [] d 
  Cons : Env g g' d -> Term g a d -> Env g (a::g') d 

public export
data CoEnv : Ctx -> Ctx -> Ctx -> Type where 
  NilC  : CoEnv g d []
  ConsC : CoEnv g d d' -> Stack g a d -> CoEnv g d (a :: d') 

renVar : Thin g g' -> Elem a g' -> Elem a g
renVar Stop v = v
renVar (Drop x) v = There $ renVar x v
renVar (Keep x) Here = Here
renVar (Keep x) (There y) = There $ renVar x y

mutual
  export
  rename : Thin g g' -> Thin d d' -> Cmd g' d' -> Cmd g d 
  rename tht thc (C t c) 
    = C (renameTerm tht thc t) (renameCoTerm tht thc c) 

  export
  renameCoTerm : Thin g g' -> Thin d d' -> CoTerm g' a d' -> CoTerm g a d 
  renameCoTerm tht thc (CoVal v) = CoVal $ renameValue tht thc v
  renameCoTerm tht thc (Mut c) = Mut $ rename (Keep tht) thc c 

  export
  renameValue : Thin g g' -> Thin d d' -> Stack g' a d' -> Stack g a d 
  renameValue tht thc (CoVar x)  = CoVar $ renVar thc x  
  renameValue tht thc (Para x y) = Para (renameValue tht thc x) (renameValue tht thc y) 
  renameValue tht thc (Fst x)    = Fst $ renameValue tht thc x
  renameValue tht thc (Snd x)    = Snd $ renameValue tht thc x 
  renameValue tht thc (AppC x y) = ?appc --Lam $ rename (Keep tht) (Keep thc) x
  renameValue tht thc Empty      = Empty 
  renameValue _ _ (SLam _) = ?renameValue_missing_case_1
  renameValue tht thc (Hd _) = ?renameValue_missing_case_1'
  renameValue tht thc (Tail _) = ?renameValue_missing_case_2

  renameTerm : Thin g g' -> Thin d d' -> Term g' a d' -> Term g a d 
  renameTerm tht thc (Var x)    = Var $ renVar tht x  
  renameTerm tht thc (Mu x)     = Mu $ rename tht (Keep thc) x  
  renameTerm tht thc (MatPar x) = MatPar $ rename tht (Keep (Keep thc)) x 
  renameTerm tht thc (MatR x y) = MatR (rename tht (Keep thc) x) (rename tht (Keep thc) y) 
  renameTerm tht thc (Lam x)    = ?x00 --AppC (renameValue tht thc x) (renameCoTerm tht thc y)
  renameTerm _ _ (CApp _ _) = ?renameTerm_missing_case_1
  renameTerm tht thc (CoCaseStr _ _) = ?renameTerm_missing_case_1''


subst1 : Cmd (a :: g) d -> Term g a d -> Cmd g d
cosubst1 : Cmd g (a :: d) -> Stack g a d -> Cmd g d

cosubst2 : Cmd g (a :: b :: d) -> Stack g a d -> Stack g b d -> Cmd g d

reduce : {g, d : Ctx} -> Cmd g d -> Maybe (Cmd g d)
reduce (C t (Mut c))                  = Just $ subst1 c t
reduce (C (Mu c) (CoVal cv))          = Just $ cosubst1 c cv 
reduce (C (Lam x) (CoVal (AppC y z))) = Just $ ?reduce_rhs_10
reduce (C (MatR x _) (CoVal (Fst z))) = Just $ cosubst1 x z
reduce (C (MatR _ y) (CoVal (Snd z))) = Just $ cosubst1 y z
reduce (C (MatPar x) (CoVal (Para y z))) = Just $ cosubst2 x y z
reduce (C (CApp x y) (CoVal (SLam z)))   = Just $ ?reduce_rhs_13
reduce (C (CoCaseStr c _) (CoVal (Hd x)))   = Just $ cosubst1 c x 
reduce (C (CoCaseStr _ c') (CoVal (Tail x))) = Just $ cosubst1 c' x
reduce _ = Nothing
