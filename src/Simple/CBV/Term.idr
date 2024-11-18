module Simple.CBV.Term

import Data.List.Elem

public export
data Ty = 
  A | Imp Ty Ty | Ten Ty Ty | Sum Ty Ty | NAT | One | LIST | Not Ty 

public export 
Ctx : Type 
Ctx = List Ty 

mutual 
  public export
  data Cmd : Ctx -> Ctx -> Type where 
    C : {a : Ty} -> Term g a d -> CoTerm g a d -> Cmd g d
    Let : {b : Ty} -> Cmd g (b::d) -> Cmd (b::g) d -> Cmd g d

  public export
  data Term : Ctx -> Ty -> Ctx -> Type where
    Val  : Value g a d -> Term g a d
    Mu   : Cmd g (a::d) -> Term g a d

  public export
  data Value : Ctx -> Ty -> Ctx -> Type where    
    Var  : Elem a g -> Value g a d
    Pair : Value g a d -> Value g b d -> Value g (Ten a b) d
    Inl : {x, y : Ty} -> Value g x d -> Value g (Sum x y) d
    Inr : {x, y : Ty} -> Value g y d -> Value g (Sum x y) d
    Lam : Cmd (a::g) (b::d) -> Value g (Imp a b) d
--    NotV : CoTerm g e d -> Value g (Not e) d 
    Init : Value g One d 
    Zero : Value g NAT d 
    Succ : Value g NAT d -> Value g NAT d 
    NilV : Value g LIST d
    ConsV : Value g NAT d -> Value g LIST d -> Value g LIST d 

  public export
  data CoTerm : Ctx -> Ty -> Ctx -> Type where
    CoVar : Elem a d -> CoTerm g a d
    Empty : CoTerm g a d
    Mut   : Cmd (a::g) d -> CoTerm g a d
    MatP  : {x, y : Ty} -> Cmd (x::y::g) d -> CoTerm g (Ten x y) d
    MatS  : {x : Ty} -> Cmd (x::g) d -> Cmd (y::g) d -> CoTerm g (Sum x y) d 
    AppC  : Value g a d -> CoTerm g b d -> CoTerm g (Imp a b) d
--    NotC : Term g a d -> CoTerm g (Not a) d 
    CaseList : Cmd g d
            -> Cmd (NAT :: LIST :: g) d
            -> CoTerm g LIST d

public export
data Thin : Ctx -> Ctx -> Type where 
  Stop : Thin [][] 
  Drop : Thin g d -> Thin (a :: g) d
  Keep : Thin g d -> Thin (a :: g) (a :: d)

public export
data Env : Ctx -> Ctx -> Ctx -> Type where 
  Nil  : Env g [] d 
  Cons : Env g g' d -> Value g a d -> Env g (a::g') d 

public export
data CoEnv : Ctx -> Ctx -> Ctx -> Type where 
  NilC  : CoEnv g d Nil 
  ConsC : CoEnv g d d' -> CoTerm g a d -> CoEnv g d (a :: d') 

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
  rename tht thc (Let t c) = 
    Let (rename tht (Keep thc) t) (rename (Keep tht) thc c)

  export
  renameTerm : Thin g g' -> Thin d d' -> Term g' a d' -> Term g a d 
  renameTerm tht thc (Val v) = Val $ renameValue tht thc v
  renameTerm tht thc (Mu c) = Mu $ rename tht (Keep thc) c

  export
  renameValue : Thin g g' -> Thin d d' -> Value g' a d' -> Value g a d 
  renameValue tht thc (Var x)    = Var $ renVar tht x  
  renameValue tht thc (Pair x y) = Pair (renameValue tht thc x) (renameValue tht thc y) 
  renameValue tht thc (Inl x)    = Inl $ renameValue tht thc x
  renameValue tht thc (Inr x)    = Inr $ renameValue tht thc x 
  renameValue tht thc (Lam x)    = Lam $ rename (Keep tht) (Keep thc) x
  renameValue _ _ Zero = Zero
  renameValue tht thc (Succ t) = Succ $ renameValue tht thc t 
  renameValue _ _ Init = Init
  renameValue _ _ NilV = NilV
  renameValue tht thc (ConsV a m) = ?renameValue_missing_case_3

  renameCoTerm : Thin g g' -> Thin d d' -> CoTerm g' a d' -> CoTerm g a d 
  renameCoTerm tht thc (CoVar x)  = CoVar $ renVar thc x  
  renameCoTerm tht thc Empty      = Empty 
  renameCoTerm tht thc (Mut x)    = Mut $ rename (Keep tht) thc x  
  renameCoTerm tht thc (MatP x)   = MatP $ rename (Keep (Keep tht)) thc x 
  renameCoTerm tht thc (MatS x y) = MatS (rename (Keep tht) thc x) (rename (Keep tht) thc y) 
  renameCoTerm tht thc (AppC x y) = AppC (renameValue tht thc x) (renameCoTerm tht thc y)
  renameCoTerm tht thc (CaseList a m) 
    = CaseList (rename tht thc a) (rename (Keep (Keep tht)) thc m)

public export
ids : {g : Ctx} -> Thin g g
ids {g = []} = Stop
ids {g = (x :: xs)} = Keep (ids {g=xs})

public export
wk : {g : Ctx} -> Thin (v :: g) g
wk = Drop ids

leftAct : {d : Ctx} -> Env g g' d -> Thin sig g -> Env sig g' d 
leftAct [] env = []
leftAct (Cons sig t) th = Cons (leftAct sig th) (renameValue th ids t)

rightAct : {g : Ctx} -> CoEnv g d d' -> Thin sig d -> CoEnv g sig d' 
rightAct NilC env = NilC
rightAct (ConsC sig t) th = ConsC (rightAct sig th) (renameCoTerm ids th t)

dropS : {g, d : Ctx} -> Env g g' d -> Env (a :: g) g' d 
dropS sub = leftAct sub wk 

keepS : {g, d : Ctx} -> Env g g' d -> Env (a :: g) (a :: g') d 
keepS sub = Cons (dropS sub) (Var Here)

dropC : {g, d : Ctx} -> CoEnv g d d' -> CoEnv g (a :: d) d' 
dropC sub = rightAct sub wk 

keepC : {g, d : Ctx} -> CoEnv g d d' -> CoEnv g (a :: d) (a :: d')
keepC env = ConsC (dropC env) (CoVar Here)

public export
wkL : {g, d : Ctx} -> Value g x d -> Value (y :: g) x d
wkL v = renameValue wk ids v 

wkCmdL : {g, d : Ctx} -> Cmd g d -> Cmd (y :: g) d

wkCmdR : {g, d : Ctx} -> Cmd g d -> Cmd g (y :: d)

public export
wkVR : {g, d : Ctx} -> Value g x d -> Value g x (a::d)
wkVR v = renameValue ids wk v 

wkR : {g, d : Ctx} -> Env g g' d -> Env g g' (v :: d)
wkR [] = []
wkR (Cons env v) = Cons (wkR env) (renameValue ids wk v)

wkRC : {g, d : Ctx} -> CoEnv g d d' -> CoEnv (v::g) d d'
wkRC NilC = NilC
wkRC (ConsC env v) = ConsC (wkRC env) (renameCoTerm wk ids v)

public export
idSub : {g, d : Ctx} -> Env g g d 
idSub {g = []} = [] 
idSub {g = (x :: xs)} = keepS $ idSub {g = xs} 

public export
idCoSub : {g, d : Ctx} -> CoEnv g d d 
idCoSub {d = []} = NilC 
idCoSub {d = (x :: xs)} = keepC $ idCoSub {d = xs} 

subVar : Env g g' d -> Elem a g' -> Value g a d
subVar (Cons x y) Here = y 
subVar (Cons y z) (There x) = subVar y x  

subCoVar : CoEnv g d d' -> Elem a d' -> CoTerm g a d
subCoVar (ConsC x y) Here = y 
subCoVar (ConsC y z) (There x) = subCoVar y x 

mutual
  subst : {g, d, d', g' : Ctx} -> Env g g' d -> CoEnv g d d' -> Cmd g' d' -> Cmd g d
  subst subt subc (C t c) = C (substTerm subt subc t) (substCoTerm subt subc c) 
  subst subt subc (Let c1 c2) = 
    Let (subst (wkR subt) (keepC subc) c1) (subst (keepS subt) (wkRC subc) c2)

  substTerm : {g, d, d', g' : Ctx} -> {a : Ty} -> Env g g' d -> CoEnv g d d' -> Term g' a d' -> Term g a d 
  substTerm subt subc (Val x) = Val $ substValue subt subc x  
  substTerm subt subc (Mu x) 
    = Mu $ subst (wkR subt) (keepC subc) x 

  substValue : {g, d, d', g' : Ctx} -> {a : Ty} -> Env g g' d -> CoEnv g d d' -> Value g' a d'  -> Value g a d
  substValue subt subc (Var x)    = subVar subt x 
  substValue subt subc (Pair x y) = Pair (substValue subt subc x) (substValue subt subc y) 
  substValue subt subc (Inl x)    = Inl (substValue subt subc x)
  substValue subt subc (Inr x)    = Inr (substValue subt subc x) 
  substValue subt subc (Lam x)    = Lam $ subst (wkR (keepS subt)) (wkRC (keepC subc)) x
  substValue _ _ Zero = Zero
  substValue subt subc (Succ t) = Succ $ substValue subt subc t 
  substValue _ _ Init = Init
  substValue _ _ NilV = NilV
  substValue subt subc (ConsV a m) = ConsV (substValue subt subc a) (substValue subt subc m)

  substCoTerm : {g, d, d', g' : Ctx} -> {a : Ty} -> Env g g' d -> CoEnv g d d' -> CoTerm g' a d' -> CoTerm g a d 
  substCoTerm subt subc (CoVar x)  = subCoVar subc x 
  substCoTerm subt subc Empty      = Empty 
  substCoTerm subt subc (Mut x)    = Mut $ subst (keepS subt) (wkRC subc) x   
  substCoTerm subt subc (MatP x)   = MatP $ subst (keepS (keepS subt)) (wkRC (wkRC subc)) x
  substCoTerm subt subc (MatS x y) = MatS (subst (keepS subt) (wkRC subc) x) (subst (keepS subt) (wkRC subc) y) 
  substCoTerm subt subc (AppC x y) = AppC (substValue subt subc x) (substCoTerm subt subc y) 
  substCoTerm subt subc (CaseList a m) = CaseList ?xx ?substCoTerm_missing_case_1

public export
subst1 : {g, d : Ctx} -> {a : Ty} -> Cmd (a::g) d -> Value g a d -> Cmd g d
subst1 c v = subst (Cons idSub v) idCoSub c 

subst2 : {g, d : Ctx} -> {a : Ty} -> Cmd (a::b::g) d 
    -> Value g a d -> Value g b d -> Cmd g d

public export
cosubst1 : {g, d : Ctx} -> {a : Ty} -> Cmd g (a::d) -> CoTerm g a d -> Cmd g d
cosubst1 c co = subst idSub (ConsC idCoSub co) c

subCmd : {g, d : Ctx} -> {b : Ty} 
    -> Cmd g (b :: d) -> Cmd (b :: g) d -> Cmd g d
subCmd c1 c2 = subst idSub (ConsC idCoSub (Mut c2)) c1

public export
reduce : {g, d : Ctx} -> Cmd g d -> Maybe (Cmd g d)
reduce (Let l r) = Just $ subCmd l r 
reduce (C (Mu   c)       e )           = Just $ cosubst1 c e
reduce (C (Val  v) (Mut  c))           = Just $ subst1 c v
reduce (C (Val (Pair t u)) (MatP c))   = Just $ subst1 (subst1 c (wkL t)) u 
reduce (C (Val (Inl v)) (MatS l _))    = Just $ subst1 l v 
reduce (C (Val (Inr v)) (MatS _ r))    = Just $ subst1 r v
reduce (C (Val (Lam c)) (AppC t e))    = Just $ cosubst1 (subst1 c (wkVR t)) e
reduce (C (Val v) Empty) = Nothing 
reduce (C (Val NilV) (CaseList acc _)) = Just $ acc
reduce (C (Val (ConsV x y)) (CaseList _ mult)) = Just $ subst2 mult x y 
reduce _ = Nothing 

public export
iter : (a -> Maybe a) -> a -> a
iter step = loop
  where
  loop : a -> a
  loop t = case step t of
    Nothing => t
    Just t2 => assert_total $ loop t2

public export
stepIter : {g, d : List Ty} -> Cmd g d -> Cmd g d
stepIter = iter reduce

wkCoL : CoTerm g a d -> CoTerm (x::g) a d
wkCoR : CoTerm g a d -> CoTerm g a (x::d)


merge : {a, b, c : Ty} -> Cmd [a] [c] -> Cmd [b] [c] -> Cmd [Sum a b] [c]
merge l r = C (Val $ Var Here) (wkCoL $ (MatS l r))

-- backwards, it should deconstruct the Nat first
natElim :  {a : Ty} -> Cmd [] [a] -> Cmd [a, NAT] [a] -> Cmd [NAT] [a]
natElim acc plus = 
  Let (wkCmdR $ wkCmdL acc) 
    (Let (wkCmdR plus) (C ?xxs ?yy))

natCase : Cmd [NAT] [Sum One NAT]

swapCoR : CoTerm g ty (a::b::d) -> CoTerm g ty (b :: a :: d)

Maybe : Ty -> Ty 
Maybe a = Sum One a 

Nothing : {a : Ty} ->  Term g (Maybe a) d  
Nothing = Val $ Inl Init 

Just : {a : Ty} -> Value g a d -> Term g (Maybe a) d  
Just t = Val $ Inr t 



maybeElim : {a, b : Ty} -> Cmd [] [b] -> Cmd [a] [b] -> Cmd [Maybe a] [b] 
maybeElim nothing just = 
  Let (C (Val $ Var Here) 
    (MatS 
      (?wks $ wkCmdL $ wkCmdR $ nothing) 
      ?r)) ?bx 

natElim' :  {a : Ty} -> Cmd [] [a] -> Cmd [a, NAT] [a] -> Cmd [NAT] [a]
natElim' acc plus = 
  Let (C (Val $ Var Here) 
    (swapCoR $ wkCoR $ wkCoL $ Mut $ natCase)) 
      (C (Val $ Var Here) 
        (MatS 
          (wkCmdL $ wkCmdL (wkCmdL acc)) 
          ?c2))

-- split NAT into Z or NAT 
-- feed Zero to acc
-- feed NAT to plus (??)
-- try Maybe Elim first!
-- then the missing variable is given by the letrec 
-- try a version with two outputs/inputs

--    NatRec : 
--  pnatElim : (() -> a) -> ((a, Nat) -> a) -> Nat -> a 
--  pnatElim z s = pfix (\(nat, rem) =>
--    (z +++ (\a => s (rem, a))) $ natCase nat) 

--  pnatElim' : (() -> a) -> ((Nat, a) -> a) -> Nat -> a 
--  pnatElim' z s = pfix 
--    (((z . fst) +++ s) . distL . first natCase)

