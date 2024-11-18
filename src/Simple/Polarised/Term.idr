module Simple.Polarised.Term 

infixr 5 ~> 

public export
data Kind : Type where 
  Set : Kind 
  Op : Kind 

public export
data Ty : Kind -> Type where 
  Zero : Ty k
  Add : Ty k -> Ty k -> Ty k 
  One : Ty k
  Mult : Ty k -> Ty k -> Ty k 

Ten : Ty Set -> Ty Set -> Ty Set 
Ten = Mult  

Sum : Ty Set -> Ty Set -> Ty Set 
Sum = Add  

Par : Ty Op -> Ty Op -> Ty Op 
Par = Mult  

With : Ty Op -> Ty Op -> Ty Op 
With = Add  

public export
data Ctx : Type where
  Nil : Ctx
  (::) : Ty k -> Ctx -> Ctx

public export
(++) : Ctx -> Ctx -> Ctx 
(++) [] as = as 
(++) (x::xs) as = x :: (xs ++ as)

public export
data Elem : Ty k -> Ctx -> Type where 
  Here : Elem x (x :: xs)
  There : Elem x ys -> Elem x (y::ys)

mutual 
  public export
  data Cmd : Ctx -> Ctx -> Type where 
    C   : {a : Ty k} -> TermP g a d -> CoTermP g a d -> Cmd g d
    OpC : {a : Ty k} -> CoTermN g a d -> TermN g a d -> Cmd g d
    Comp : Cmd [a] [b] -> Cmd [b] [c] -> Cmd [a] [c]

  public export
  data TermP : Ctx -> Ty k -> Ctx -> Type where
    Val  : Value g a d -> TermP g a d
    Mu   : Cmd g (a::d) -> TermP g a d

  public export
  data Value : Ctx -> Ty k -> Ctx -> Type where    
    VarP  : Elem a g -> Value g a d
    Pair : Value g a d -> Value g b d -> Value g (Ten a b) d
    Inl : {x, y : Ty Set} -> Value g x d -> Value g (Sum x y) d
    Inr : {x, y : Ty Set} -> Value g y d -> Value g (Sum x y) d
    Init : Value g One d
     
  public export
  data CoTermP : Ctx -> Ty k -> Ctx -> Type where
    CoVarP : Elem a d -> CoTermP g a d
    Empty' : CoTermP g a d
    Mut'   : Cmd (a::g) d -> CoTermP g a d
    MatP  : {x, y : Ty Set} -> Cmd (x::y::g) d -> CoTermP g (Ten x y) d
    MatS  : {x : Ty Set} -> Cmd (x::g) d -> Cmd (y::g) d -> CoTermP g (Sum x y) d 

  public export
  data CoTermN : Ctx -> Ty k -> Ctx -> Type where
    Mut   : Cmd (a::g) d                 -> CoTermN g a d
    CoVal : Stack g a d                  -> CoTermN g a d

  public export
  data Stack : Ctx -> Ty k -> Ctx -> Type where
    VarN   : Elem a d                   -> Stack g a d
    Empty  : Stack g a d
    Fst    : Stack g a d                -> Stack g (With a b) d 
    Snd    : Stack g b d                -> Stack g (With a b) d 
    Para   : Stack g a d -> Stack g b d -> Stack g (Par a b) d

  data TermN : Ctx -> Ty k -> Ctx -> Type where
    CoVarN  : {a : Ty Op} -> Elem a g -> TermN g a d
    Mu'     : {a : Ty Op} -> Cmd g (a::d) -> TermN g a d
    MatR    : {a, b : Ty Op}  -> Cmd g (a::d) 
          -> Cmd g (b::d)     -> TermN g (With a b) d
    MatPar  : Cmd g (a::b::d) -> TermN g (Par a b) d
 

exId : {a : Ty Set} -> Cmd [a] [a]
exId = C (Val $ VarP Here) (CoVarP Here)

exId' : {a : Ty Op} -> Cmd [a] [a]
exId' = OpC (CoVal $ VarN Here) (CoVarN Here)

comp : Cmd [a] [b] -> Cmd [b] [c] -> Cmd [a] [c]
comp c1 c2 = C ?xx ?slxs 

exInL : {a, b : Ty Set} -> Cmd [a] [Sum a b]
exInL = C (Val $ Inl $ VarP Here) (CoVarP Here)

exFst :  {a, b : Ty Op} -> Cmd [With a b] [a]
exFst = OpC (CoVal $ Fst $ VarN Here) (CoVarN Here) 

exPair : {a, b : Ty Set} -> Cmd [a, b] [Ten a b]
exPair = C (Val $ Pair (VarP Here) (VarP $ There Here)) (CoVarP Here)

exPar : {a, b : Ty Op} -> Cmd [Par a b] [a, b]  
exPar = OpC (CoVal $ Para (VarN Here) (VarN $ There Here)) (CoVarN Here) 



{-}
data Thin : Ctx -> Ctx -> Type where 
  Stop : Thin Nil Nil 
  Drop : Thin g d -> Thin (a :: g) d
  Keep : Thin g d -> Thin (a :: g) (a :: d)

public export
data Env : Ctx -> Ctx -> Ctx -> Type where 
  NilV  : Env g Nil d 
  ConsV : Env g g' d -> Value k g a d -> Env g (a::g') d 

public export
data CoEnv : Ctx -> Ctx -> Ctx -> Type where 
  NilC  : CoEnv g d Nil 
  ConsC : CoEnv g d d' -> Match k g a d -> CoEnv g d (a :: d') 

mutual
  subst : {g, d, d', g' : Ctx} -> Env g g' d -> CoEnv g d d' -> Cmd k g' d' -> Cmd k g d
  subst subt subc (C t c) = C (substTerm subt subc t) (substCoTerm subt subc c) 
  subst subt subc (CNeg t c) = CNeg (substCoTerm subt subc t) (substTerm subt subc c) 

  substTerm : {g, d, d', g' : Ctx} -> {a : Ty k} 
          -> Env g g' d -> CoEnv g d d' -> Expr k g' a d' -> Expr k g a d 

  substValue : {g, d, d', g' : Ctx} -> {a : Ty k} 
            -> Env g g' d -> CoEnv g d d' -> Value k g' a d' -> Value k g a d

  substCoTerm : {g, d, d', g' : Ctx} -> {a : Ty k} 
            -> Env g g' d -> CoEnv g d d' -> Match k g' a d' -> Match k g a d 

cosubst1  : Cmd k g (a :: d) -> Match k g a d -> Cmd k g d

cosubst' : Cmd Op g (a :: d) -> Value Op g a d -> Cmd Op g d

subst1 : Cmd k (a :: g) d -> Value k g a d -> Cmd k g d
subst2 : Cmd k (x :: (y :: g)) d 
  -> Value k g x d -> Value k g y d -> Cmd k g d

subst1' : Cmd Op (a :: g) d -> Match Op g a d -> Cmd Op g d

reduce : (k : Kind) -> {g, d : Ctx} -> Cmd k g d -> Maybe (Cmd k g d)
reduce Set (C (Mu c) e)                  = Just $ cosubst1 c e
reduce Set (C (Val v) (Mut c))           = Just $ subst1 c v 
reduce Set (C (Val (Var x)) c)           = Nothing 
reduce Set (C (Val (Pair x y)) (MatP c)) = Just $ subst2 c x y 
reduce Set (C (Val (Inl x)) (MatS c _))  = Just $ subst1 c x 
reduce Set (C (Val (Inr x)) (MatS _ c))  = Just $ subst1 c x 
reduce Set _ = Nothing

reduce Op (CNeg t (Mu' c)) = Just $ subst1' c t
reduce Op (CNeg (Mut' x) (Val c)) = Just $ cosubst' x c
reduce Op (CNeg (MatR x) (Val c)) = ?reduce_missing_case_7
reduce Op (CNeg (AppC x y) (Val c)) = ?reduce_missing_case_8
reduce Op (CNeg (MatS' x y) (Val c)) = ?reduce_missing_case_9
reduce Op _ = Nothing
