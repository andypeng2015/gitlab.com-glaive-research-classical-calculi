module Simple.Polarised.Term
import Ctxs.Run
import Simple.Polarised.Ty

export infixr 5 ~>

public export
data Ctx : Type where
  Nil : Ctx
  (::) : {k : Kind} -> Ty k -> Ctx -> Ctx

public export
(++) : Ctx -> Ctx -> Ctx
(++) [] as = as
(++) (x::xs) as = x :: (xs ++ as)

public export
data Elem : (k : Kind) -> Ty k -> Ctx -> Type where
  Here  : Elem k x (x :: xs)
  There : Elem k x ys -> Elem k x (y::ys)

mutual
  public export
  -- +ve and -ve Commands are indexed by a kind
  data Cmd : Ctx -> Kind -> Ctx -> Type where
    CPos : {a : Ty Set} -> TermP g a d   -> CoTermP g a d -> Cmd g Set d
    CNeg : {a : Ty Op}  -> CoTermN g a d -> TermN g a d -> Cmd g Op d

  -- +ve terms
  public export
  data TermP : Ctx -> Ty Set -> Ctx -> Type where
    MuP : Cmd g Set (a::d) -> TermP g a d
    Val : Value g a d       -> TermP g a d

  -- -ve coterms
  public export
  data CoTermN : Ctx -> Ty Op -> Ctx -> Type where
    MutN   : Cmd (a::g) Op d              -> CoTermN g a d
    CoVal  : Stack g a d                  -> CoTermN g a d

  -- +ve Values
  public export
  data Value : Ctx -> Ty Set -> Ctx -> Type where
    VarP  : Elem Set a g -> Value g a d
    Pair  : {a, b : Ty Set} -> Value g a d -> Value g b d -> Value g (Ten a b) d
    Inl   : {x, y : Ty Set} -> Value g x d -> Value g (Sum x y) d
    Inr   : {x, y : Ty Set} -> Value g y d -> Value g (Sum x y) d
    Init  : Value g One d
    NotNR : {e : Ty Op} -> Stack g e d -> Value g (NotN e) d
    DownR : {e : Ty Op} -> TermN g e d -> Value g (Down e) d

  -- -ve Values
  public export
  data Stack : Ctx -> Ty Op -> Ctx -> Type where
    VarN   : Elem Op a d -> Stack g a d
    Empty  : Stack g a d
    Fst    : {a : Ty Op} -> Stack g a d -> Stack g (With a b) d
    Snd    : {b : Ty Op} -> Stack g b d -> Stack g (With a b) d
    Para   : {a, b : Ty Op} -> Stack g a d -> Stack g b d -> Stack g (Par a b) d
    True  : Stack g One d
    NotPL : {e : Ty Set} -> Value g e d -> Stack g (NotP e) d
    UpL   : {e : Ty Set} -> CoTermP g e d -> Stack g (Up e) d

  -- +ve coterms
  public export
  data CoTermP : Ctx -> Ty Set -> Ctx -> Type where
    CoVarP : Elem Set a d -> CoTermP g a d
    EmptyP : CoTermP g a d
    MutP : Cmd (a::g) Set d -> CoTermP g a d
    MatchPair : {x, y : Ty Set} -> Cmd (x::y::g) Set d -> CoTermP g (Ten x y) d
    Case : {x, y : Ty Set} -> Cmd (x::g) Set d -> Cmd (y::g) Set d -> CoTermP g (Sum x y) d
    MatchNegL : {a : Ty Op} -> Cmd g Set (a::d) -> CoTermP g (NotN a) d
    MatchDown : {a : Ty Op} -> Cmd (a::g) Set d -> CoTermP g (Down a) d

  -- -ve terms
  data TermN : Ctx -> Ty Op -> Ctx -> Type where
    CoVarN : {a : Ty Op} -> Elem Op a g -> TermN g a d
    MuN : {a : Ty Op} -> Cmd g Op (a::d) -> TermN g a d
    CoCase : {a, b : Ty Op} -> Cmd g Op (a::d)
           -> Cmd g Op (b::d) -> TermN g (With a b) d
    CoMatchPar : {a, b : Ty Op} -> Cmd g Op (a::b::d) -> TermN g (Par a b) d
    CoMatchNegR : {a : Ty Set} -> Cmd (a::g) Op d -> TermN g (NotP a) d
    CoMatchUp : {a : Ty Set}   -> Cmd g Op (a::d) -> TermN g (Up a) d

-- Positive identity
posId : {a : Ty Set} -> Cmd [a] Set [a]
posId = CPos (Val $ VarP Here) (CoVarP Here)

--notCursed : Cmd [(With a b)] Set [Ten a b]
-- Pair (Fst $ Var Here) (Snd $ Var Here)
notCursed : Cmd [Down (With a b)] Set [Ten (Down a) (Down b)]
notCursed = CPos (Val $ DownR $ CoCase (?xl) ?vs) ?xSetr

-- Injection into a strict sum
posInL : {a, b : Ty Set} -> Cmd [a] Set [Sum a b]
posInL = CPos (Val $ Inl $ VarP Here) (CoVarP Here)

negFst' :  {a, b : Ty Op} -> Cmd [With a b] Set [a]
negFst' = CPos (Val $ NotNR $ Fst $ VarN Here) (MatchNegL ?x)

-- Projection from a lazy product
negFst :  {a, b : Ty Op} -> Cmd [With a b] Op [a]
negFst = CNeg (CoVal $ Fst $ VarN Here) (CoVarN Here)

-- Intro for positive pair
posPair : {a, b : Ty Set} -> Cmd [a, b] Set [Ten a b]
posPair = CPos (Val $ Pair (VarP Here) (VarP $ There Here)) (CoVarP Here)

-- Elimination for a negative sum
negPar : {a, b : Ty Op} -> Cmd [Par a b] Op [a, b]
negPar = CNeg (CoVal $ Para (VarN Here) (VarN $ There Here)) (CoVarN Here)

usePar : {a, b : Ty Op} -> Cmd [Par a b] Op [a, b]
usePar = CNeg (CoVal $ Para (VarN Here) (VarN $ There Here)) (CoVarN Here)

data Env : Ctx -> Ctx -> Ctx -> Type where
  NilV  : Env g [] d
  ConsV : Env g g' d -> Value g a d -> Env g (a::g') d
  ConsT : Env g g' d -> TermN g a d -> Env g (a::g') d

public export
data CoEnv : Ctx -> Ctx -> Ctx -> Type where
  NilS  : CoEnv g [] d
  ConsS : CoEnv g d' d -> Stack   g a d -> CoEnv g (a :: d') d
  ConsC : CoEnv g d' d -> CoTermP g a d -> CoEnv g (a :: d') d

subVar : Env g g' d -> Elem Set a g' -> Value g a d
subVar (ConsV x y) Here = y
subVar (ConsV x z) (There y) = subVar x y
subVar (ConsT x z) (There y) = subVar x y

subVarN : Env g g' d -> Elem Op a g' -> TermN g a d
subVarN (ConsT x y) Here = y
subVarN (ConsV x z) (There y) = subVarN x y
subVarN (ConsT x z) (There y) = subVarN x y

subCoVar : CoEnv g d' d -> Elem Set a d' -> CoTermP g a d
subCoVar (ConsC x y) Here = y
subCoVar (ConsS y z) (There x) = subCoVar y x
subCoVar (ConsC y z) (There x) = subCoVar y x

subCoVarP : CoEnv g d' d -> Elem Op a d' -> Stack g a d
subCoVarP (ConsS x y) Here = y
subCoVarP (ConsS y z) (There x) = subCoVarP y x
subCoVarP (ConsC y z) (There x) = subCoVarP y x

-- Thinnings
data Thin : Ctx -> Ctx -> Type where
  Stop : Thin [][]
  Drop : Thin g d -> Thin (a :: g) d
  Keep : Thin g d -> Thin (a :: g) (a :: d)

public export
renVar : Thin g g' -> Elem k a g' -> Elem k a g
renVar Stop v = v
renVar (Drop x) v = There $ renVar x v
renVar (Keep x) Here = Here
renVar (Keep x) (There y) = There $ renVar x y

public export
ids : {g : Ctx} -> Thin g g
ids {g = []} = Stop
ids {g = (x :: xs)} = Keep (ids {g=xs})

public export
DropT : {g : Ctx} -> Thin (v :: g) g
DropT = Drop ids

mutual
  rename : Thin g g' -> Thin d d' -> Cmd g' k d' -> Cmd g k d
  rename tht thc (CPos t c)   = CPos (renameTermP tht thc t) (renameCoTermP tht thc c)
  rename tht thc (CNeg t c) = CNeg (renameCoTermN tht thc t) (renameTermN tht thc c)

  renameTermP : Thin g g' -> Thin d d' -> TermP g' a d' -> TermP g a d
  renameTermP tht thc (Val v) = Val $ renameValue tht thc v
  renameTermP tht thc (MuP c) = MuP $ rename tht (Keep thc) c

  renameValue : Thin g g' -> Thin d d' -> Value g' a d' -> Value g a d
  renameValue tht thc (VarP x) = VarP $ renVar tht x
  renameValue tht thc (Pair x y) = Pair (renameValue tht thc x) (renameValue tht thc y)
  renameValue tht thc (Inl x) = Inl $ renameValue tht thc x
  renameValue tht thc (Inr x) = Inr $ renameValue tht thc x
  renameValue _ _ Init = Init
  renameValue tht thc (NotNR x)  = NotNR $ renameStack tht thc x
  renameValue tht thc (DownR x)  = DownR $ renameTermN tht thc x
--  renameValue tht thc (FixV s c) =  FixV s $ rename (Keep tht) (Keep thc) c
--  renameValue tht thc (In v) = In $ renameValue tht thc v

  renameStack : Thin g g' -> Thin d d' -> Stack g' a d' -> Stack g a d
  renameStack tht thc (VarN x)   = VarN $ renVar thc x
  renameStack tht thc (Para x y) = Para (renameStack tht thc x) (renameStack tht thc y)
  renameStack tht thc (Fst x)    = Fst $ renameStack tht thc x
  renameStack tht thc (Snd x)    = Snd $ renameStack tht thc x
  renameStack tht thc Empty      = Empty
  renameStack tht thc (NotPL x)  = NotPL $ renameValue tht thc x
  renameStack tht thc (UpL x)    = UpL $ renameCoTermP tht thc x
  renameStack _ _ True = True

  renameTermN : Thin g g' -> Thin d d' -> TermN g' a d' -> TermN g a d
  renameTermN tht thc (CoVarN x)  = CoVarN $ renVar tht x
  renameTermN tht thc (MuN x)     = MuN $ rename tht (Keep thc) x
  renameTermN tht thc (CoMatchPar x)  = CoMatchPar $ rename tht (Keep (Keep thc)) x
  renameTermN tht thc (CoCase x y)  = CoCase (rename tht (Keep thc) x) (rename tht (Keep thc) y)
  renameTermN tht thc (CoMatchNegR x) = CoMatchNegR $ rename (Keep tht) thc x
  renameTermN tht thc (CoMatchUp x)   = CoMatchUp   $ rename tht (Keep thc) x

  renameCoTermP : Thin g g' -> Thin d d' -> CoTermP g' a d' -> CoTermP g a d
  renameCoTermP tht thc (CoVarP x)  = CoVarP $ renVar thc x
  renameCoTermP tht thc EmptyP     = EmptyP
  renameCoTermP tht thc (MutP x)   = MutP $ rename (Keep tht) thc x
  renameCoTermP tht thc (MatchPair x)   = MatchPair $ rename (Keep (Keep tht)) thc x
  renameCoTermP tht thc (Case x y) = Case (rename (Keep tht) thc x) (rename (Keep tht) thc y)
--  renameCoTermP tht thc (Out c) = Out $ rename (Keep tht) thc c
  renameCoTermP tht thc (MatchNegL x) = MatchNegL $ rename tht (Keep thc) x
  renameCoTermP tht thc (MatchDown x) = MatchDown $ rename (Keep tht) thc x

  renameCoTermN : Thin g g' -> Thin d d' -> CoTermN g' a d' -> CoTermN g a d
  renameCoTermN tht thc (CoVal v) = CoVal $ renameStack tht thc v
  renameCoTermN tht thc (MutN c)  = MutN $ rename (Keep tht) thc c


leftAct : {d : Ctx} -> Env g g' d -> Thin sig g -> Env sig g' d
leftAct NilV env = NilV
leftAct (ConsV sig t) th = ConsV (leftAct sig th) (renameValue th ids t)
leftAct (ConsT sig t) th = ConsT (leftAct sig th) (renameTermN th ids t)

rightAct : {g : Ctx} -> CoEnv g d' d -> Thin sig d -> CoEnv g d' sig
rightAct NilS env = NilS
rightAct (ConsS sig t) th = ConsS (rightAct sig th) (renameStack ids th t)
rightAct (ConsC sig t) th = ConsC (rightAct sig th) (renameCoTermP ids th t)

dropS : {g, d : Ctx} -> Env g g' d -> Env (a :: g) g' d
dropS sub = leftAct sub DropT

keepS : {k : Kind} -> {g, d : Ctx} -> {a : Ty k} -> Env g g' d -> Env (a :: g) (a :: g') d
keepS {k=Set} sub = ConsV (dropS sub) (VarP Here)
keepS {k=Op}  sub = ConsT (dropS sub) (CoVarN Here)

public export
idSub : {g, d : Ctx} -> Env g g d
idSub {g = []} = NilV
idSub {g = ((::) {k} x xs)} = keepS {k} (idSub {g = xs})

drcNeg : {g, d : Ctx} -> CoEnv g d' d -> CoEnv g d' (a :: d)
drcNeg sub = rightAct sub DropT

keepC : {k : Kind} -> {g, d : Ctx} -> {a : Ty k} -> CoEnv g d' d -> CoEnv g (a :: d') (a :: d)
keepC {k=Set} env = ConsC (drcNeg env) (CoVarP Here)
keepC {k=Op} env  = ConsS (drcNeg env) (VarN Here)

public export
idCoSub : {g, d : Ctx} -> CoEnv g d d
idCoSub {d = []} = NilS
idCoSub {d = ((::) {k} x xs)} = keepC {k} $ idCoSub {d = xs}

wkR : {g, d : Ctx} -> Env g g' d -> Env g g' (v :: d)

wkRC : {g, d : Ctx} -> CoEnv g d' d -> CoEnv (v::g) d' d

mutual
  subst : {g, d, d', g' : Ctx} -> Env g g' d -> CoEnv g d' d -> Cmd g' k d' -> Cmd g k d
  subst subt subc (CPos x y) = CPos (substTermP subt subc x) (substCoTermP subt subc y)
  subst subt subc (CNeg x y) = CNeg (substCoTermN subt subc x) (substTermN subt subc y)

  substTermP : {g, d, d', g' : Ctx} -> {a : Ty Set} -> Env g g' d -> CoEnv g d' d -> TermP g' a d' -> TermP g a d
  substTermP subt subc (Val x) = Val $ substValue subt subc x
  substTermP subt subc (MuP x)
    = MuP $ subst (wkR subt) (keepC subc) x

  substCoTermN : {g, d, d', g' : Ctx} -> {a : Ty Op} -> Env g g' d -> CoEnv g d' d -> CoTermN g' a d' -> CoTermN g a d
  substCoTermN subt subc (MutN x) = MutN $ subst (keepS subt) (wkRC subc) x
  substCoTermN subt subc (CoVal x) = CoVal $ substStack subt subc x

  substCoTermP : {g, d, d', g' : Ctx} -> {a : Ty Set} -> Env g g' d -> CoEnv g d' d -> CoTermP g' a d' -> CoTermP g a d
  substCoTermP subt subc (CoVarP x) = subCoVar subc x
  substCoTermP subt subc EmptyP     = EmptyP
  substCoTermP subt subc (MutP x)   = MutP $ subst (keepS subt) (wkRC subc) x
  substCoTermP subt subc (MatchPair x)   = MatchPair $ subst (keepS (keepS subt)) (wkRC (wkRC subc)) x
  substCoTermP subt subc (Case x y) = Case (subst (keepS subt) (wkRC subc) x) (subst (keepS subt) (wkRC subc) y)
  substCoTermP subt subc (MatchNegL x) = MatchNegL $ subst (wkR subt) (keepC subc) x
  substCoTermP subt subc (MatchDown x) = MatchDown $ subst (keepS subt) (wkRC subc) x

  substTermN : {g, d, d', g' : Ctx} -> {a : Ty Op} -> Env g g' d -> CoEnv g d' d -> TermN g' a d' -> TermN g a d
  substTermN subt subc (CoVarN x) = subVarN subt x
  substTermN subt subc (MuN x)     = MuN $ subst (wkR subt) (keepC subc) x
  substTermN subt subc (CoCase x y)  = CoCase (subst (wkR subt) (keepC subc) x) (subst (wkR subt) (keepC subc) y)
  substTermN subt subc (CoMatchPar x)  = CoMatchPar (subst (wkR $ wkR subt) (keepC $ keepC subc) x)
  substTermN subt subc (CoMatchNegR x) = CoMatchNegR $ subst (keepS subt) (wkRC subc) x
  substTermN subt subc (CoMatchUp x)   = CoMatchUp   $ subst (wkR subt) (keepC subc) x

  substValue : {g, d, d', g' : Ctx} -> {a : Ty Set} -> Env g g' d -> CoEnv g d' d -> Value g' a d'  -> Value g a d
  substValue subt subc (VarP x)   = subVar subt x
  substValue subt subc (Pair x y) = Pair (substValue subt subc x) (substValue subt subc y)
  substValue subt subc (Inl x)    = Inl $ substValue subt subc x
  substValue subt subc (Inr x)    = Inr $ substValue subt subc x
  substValue subt subc Init       = Init
  substValue subt subc (NotNR x)  = NotNR $ substStack subt subc x
  substValue subt subc (DownR x)  = DownR $ substTermN subt subc x

  substStack : {g, d, d', g' : Ctx} -> {a : Ty Op} -> Env g g' d -> CoEnv g d' d -> Stack g' a d'  -> Stack g a d
  substStack subt subc (VarN x)   = subCoVarP subc x
  substStack subt subc Empty      = Empty
  substStack subt subc (Fst x)    = Fst $ substStack subt subc x
  substStack subt subc (Snd x)    = Snd $ substStack subt subc x
  substStack subt subc (Para x y) = Para (substStack subt subc x) (substStack subt subc y)
  substStack subt subc (NotPL x)  = NotPL $ substValue subt subc x
  substStack subt subc (UpL x)    = UpL $ substCoTermP subt subc x
  substStack _ _ True = True

subst1P : {g, d : Ctx} -> {a : Ty Set} -> Cmd (a :: g) k d -> Value g a d -> Cmd g k d
subst1P c v = subst (ConsV idSub v) idCoSub c

cosubst1N : {g, d : Ctx} -> {a : Ty Op} -> Cmd (a :: g) k d -> TermN g a d -> Cmd g k d
cosubst1N c t = subst (ConsT idSub t) idCoSub c

cosubst1P : {g, d : Ctx} -> {a : Ty Set} -> Cmd g k (a :: d) -> CoTermP g a d -> Cmd g k d
cosubst1P c co = subst idSub (ConsC idCoSub co) c

subst1N   : {g, d : Ctx} -> {a : Ty Op} -> Cmd g k (a :: d) -> Stack g a d -> Cmd g k d
subst1N body s = subst idSub (ConsS idCoSub s) body

subst2P : {g, d : Ctx} -> {a, b : Ty Set}
       -> Cmd (a :: (b :: g)) k d -> Value g a d -> Value g b d -> Cmd g k d
subst2P c v1 v2 = subst (ConsV (ConsV idSub v2) v1) idCoSub c

subst2N :  {g, d : Ctx} -> {a, b : Ty Op}
       -> Cmd g k (a :: b :: d) -> Stack g a d -> Stack g b d -> Cmd g k d
subst2N body s1 s2 = subst idSub (ConsS (ConsS idCoSub s2) s1) body

reduce : {g, d : Ctx} -> Cmd g k d -> Run (Cmd g k d)
reduce (CPos (MuP c) e)                    = Ok $ cosubst1P c e
reduce (CPos (Val v) (MutP c))             = Ok $ subst1P c v
reduce (CPos (Val (Pair t u)) (MatchPair c))    = Ok $ subst2P c t u
reduce (CPos (Val (Inl v)) (Case l _))     = Ok $ subst1P l v
reduce (CPos (Val (Inr v)) (Case _ r))     = Ok $ subst1P r v
reduce (CPos (Val (NotNR s)) (MatchNegL c))  = Ok $ subst1N c s
reduce (CPos (Val (DownR t)) (MatchDown c))  = Ok $ cosubst1N c t
reduce (CNeg (MutN c) t)                 = Ok $ cosubst1N c t
reduce (CNeg (CoVal s) (MuN c))          = Ok $ subst1N c s
reduce (CNeg (CoVal (Fst s)) (CoCase l _)) = Ok $ subst1N l s
reduce (CNeg (CoVal (Snd s)) (CoCase _ r)) = Ok $ subst1N r s
reduce (CNeg (CoVal (Para l r)) (CoMatchPar c)) = Ok $ subst2N c l r
reduce (CNeg (CoVal (NotPL s)) (CoMatchNegR c)) = Ok $ subst1P c s
reduce (CNeg (CoVal (UpL s)) (CoMatchUp c))  = Ok $ cosubst1P c s
reduce _ = Stop
