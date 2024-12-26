module ExpSubst.Polymorphic.Polar.Term

import ExpSubst.Polymorphic.Polar.Ty

import Ctxs.Ctx1
import Ctxs.SubList 
import Ctxs.Run 
import Data.List.Elem 

%hide Data.List1.infixr.(:::)

public export
Ctx : List Kind -> Type 
Ctx = Ctx1 Kind 

mutual
  public export
  data Cmd : Ctx ls -> Ctx rs -> Type where
    C   : TermP g Set d -> CoTermP g Set d -> Cmd g d
    COp : TermN g Op d -> CoTermN g Op d -> Cmd g d
    Let : {bienv : BiEnv n n' m m'} -> Cmd g d -> BiEnv2 bienv g g' d d' -> Cmd g' d'

  public export
  data TermP : Ctx ls -> Kind -> Ctx rs -> Type where 
    Val : Value g Set d -> TermP g Set d 
    Mu  : (a : Ty ls Set rs) -> Cmd {ls=ls, rs=rs} g (Set :: d) -> TermP g Set d

  public export
  data Value : Ctx ls -> Kind -> Ctx rs -> Type where 
    -- TODO: `k` in practice should always be Set
    VarP : Elem1 {ks} k g -> Value {ls=ks, rs} g Set d
    Pair  : Value g Set d -> Value g Set d -> Value g Set d
    Inl   : Value g Set d -> Value g Set d
    Inr   : Value g Set d -> Value g Set d
    Triv  : Value g Set d
    NotNR : Stack g Op d  -> Value g Set d --(NotN e)
    DownR : TermN g Op d  -> Value g Set d --(Down e) 
    Pack  : (a : Ty ls Set rs) -> 
      Value {ls=ls, rs=rs} g Set d -> Value g Set d
    In   :  Value g Set d -> Value g Set d

    -- Temp
    LamP : (a : Ty ls Op rs) -> (b : Ty ls Set rs) 
      -> Cmd {ls=ls, rs=rs} (Op :: g) (Set :: d) -> Value g Set d

  public export
  data CoTermP : Ctx ls -> Kind -> Ctx rs -> Type where 
    -- TODO: `k` in practice should always be Set
    CoVarP  : Elem1 {ks} k d -> CoTermP {ls, rs=ks} g Set d
    Mut     : (a : Ty ls Set rs) -> Cmd {ls=ls, rs=rs} (Set::g) d       -> CoTermP  g Set d
    MatP    : (a, b : Ty ls Set rs) -> Cmd {ls=ls, rs=rs} (Set::Set::g) d  -> CoTermP  g Set d
    MatS    : (a, b : Ty ls Set rs) -> Cmd {ls=ls, rs=rs} (Set::g) d       -> Cmd {ls=ls, rs=rs} (Set::g) d -> CoTermP g Set d
    MatNegL : (a : Ty ls Op rs) -> Cmd {ls=ls, rs=rs} g (Op::d)        -> CoTermP  g Set d -- (NotN a) 
    MatDown : (a : Ty ls Op rs) -> Cmd {ls=ls, rs=rs} (Op::g) d        -> CoTermP  g Set d -- (Down a)
    Unpack  : (f : Ty (Set :: ls) Set rs) -> Cmd  {ls=Set::ls, rs=rs} (Set :: Set ::: g) d -> CoTermP g Set d 
    Out     : (f : Ty (Set :: ls) Set rs) -> Cmd {ls=ls, rs=rs} (Set :: g) d -> CoTermP g Set d -- (Fix f)
    -- Temp
    AppP  : Value g k d -> CoTermP g k d -> CoTermP g k d

  public export
  data TermN : Ctx ls -> Kind -> Ctx rs -> Type where 
    -- TODO: `k` in practice should always be Op
    CoVarN  : Elem1 {ks} k g -> TermN {ls=ks, rs} g Op d
    MutN : (a : Ty ls Op rs) -> Cmd {ls=ls, rs=rs} g (Op::d) -> TermN g Op d
    MatR : (a, b : Ty ls Op rs) -> Cmd {ls=ls, rs=rs} g (Op::d) -> Cmd  g (Op::d) -> TermN g Op d  
    MatPar : (a, b : Ty ls Op rs) -> Cmd {ls=ls, rs=rs} g (Op::Op::d) -> TermN  g Op d
    MatNegR : (a : Ty ls Set rs) -> Cmd {ls=ls, rs=rs} (Set::g) d -> TermN g Op d
    MatUp : (a : Ty ls Set rs) -> Cmd {ls=ls, rs=rs} g (Set::d) -> TermN g Op d
    RTLam : {s : Kind} -> (f : Ty ls s (Op :: rs))
      -> Cmd  {ls=ls, rs=Op :: rs} g (s :: Op ::: d) -> TermN  g Op d    
    InN : (f : Ty ls Op (Op :: rs)) -> Cmd  {ls=ls, rs=rs} g (Op::d) -> TermN g Op d 

    -- Temp. Should this be a TermN or a Stack
    LamN : (a : Ty ls Set rs) -> (b : Ty ls Op rs)  
      -> Cmd  {ls=ls, rs=rs} (Set::g) (Op::d) -> TermN g Op d

  public export
  data Stack : Ctx ls -> Kind -> Ctx rs -> Type where 
    -- TODO: `k` in practice should always be Op
    VarN  : Elem1 {ks} k d -> Stack {ls, rs=ks} g Op d
    Empty  : Stack g Op d
    Fst    : Stack g Op d -> Stack g Op d 
    Snd    : Stack g Op d -> Stack g Op d 
    Para   : Stack g Op d -> Stack g Op d -> Stack g Op d
    NotPL : Value g Set d -> Stack g Op d
    UpL   : CoTermP g Set d -> Stack g Op d
    TLam  : (a : Ty ls Op rs) -> --{f : Ty (s :: ks) k} 
      Stack {ls=ls, rs=rs} g Op d  -> Stack g Op d
    OutN :  Stack g Op d -> Stack g Op d

    -- Temp
    AppN  : TermN g k d -> Stack g k d  -> Stack g k d

  public export
  data CoTermN : Ctx ls -> Kind -> Ctx rs -> Type where 
    Stk : Stack g Op d  -> CoTermN g Op d 
    MuN   : (a : Ty ls Op rs) -> Cmd {ls=ls, rs=rs} (Op :: g) d -> CoTermN g Op d

  0 Sub2 : {a, a', c : Ctx} -> Sub a a' d -> Ctx a -> Ctx a' -> Ctx c -> Type 
  Sub2 s g g' d = forall k . Elem1 k g -> Either (Value g' Set d) (TermN g' Op d)

  0 Stk2 : {a, b, b' : Ctx} -> Stk a b b' -> Ctx a -> Ctx b -> Ctx b' -> Type 
  Stk2 s g d d' = forall k . Elem1 k d -> Either (CoTermP g Set d') (Stack g Op d')

  -- TODO: This is only half of the environment
  data BiEnv2 : BiEnv a a' b b' -> Ctx a -> Ctx a' -> Ctx b -> Ctx b' -> Type where 
    Env2 : {suba : IsSubList al a'} -> {subb : IsSubList br b'} -> {env : Sub a a' br} 
      -> {stk : Stk al b b'} 
      -> IsSubCtx1 suba gr g' -> IsSubCtx1 subb dl d' -> Sub2 env g g' dl -> Stk2 stk gr d d' 
      -> BiEnv2 (Env suba subb env stk) g g' d d' 

mutual 
  kl2 : BiEnv2 e1 x g y d -> BiEnv2 e2 g g' d d' -> BiEnv2 (kl e1 e2) x g' y d'
  kl2 (Env2 {env=sub1, suba, subb, stk=stk1} subg subd f f1) (Env2 {env=sub2, stk} subg' subd' g g1) = 
    Env2 {suba=Id, subb=Id} Id Id 
      (kl2v {sub1, sub2, stk = stk . acts subb} subg' subd' (g1 . actsK subd) f g) 
      (kl2c {sub = sub2 . acts suba, stk1, stk2=stk} subg' subd' (g . actsK subg) f1 g1)

  kl2v : {s1 : IsSubList ar a'} -> {s2 : IsSubList bl b'} -> {sub1 : Sub _ _ _} -> {sub2 : Sub a a' bl} -> {stk: Stk _ _ _} -> IsSubCtx1 s1 gr g' -> IsSubCtx1 s2 dl d' 
    -> Stk2 stk gr suby d' -> Sub2 sub1 x g suby -> Sub2 sub2 g g' dl -> Sub2 (kle s1 s2 stk sub1 sub2) x g' d'
  kl2v subg subd g1 f1 f2 a = case f1 a of 
    (Left v)  => Left $ bindValue (Env2 {env = sub2, stk = stk} subg subd f2 g1) v
    (Right t) => Right $ bindTermN (Env2 {env = sub2, stk = stk} subg subd f2 g1) t

  kl2c : {s1 : IsSubList ar a'} -> {s2 : IsSubList bl b'} -> {sub : Sub _ _ _} -> {stk1 : Stk _ _ _} -> {stk2 : Stk _ _ _} -> IsSubCtx1 s1 gr g' -> IsSubCtx1 s2 dl d' 
    -> Sub2 sub grx g' dl -> Stk2 stk1 grx y d -> Stk2 stk2 gr d d' -> Stk2 (klc s1 s2 sub stk1 stk2) g' y d' 
  kl2c subg' subd' g f1 f2 a = case f1 a of 
    (Left c) => Left $ bindCoTermP (Env2 {env = sub, stk = stk2} subg' subd' g f2) c
    (Right s) => Right $ bindStack (Env2 {env = sub, stk = stk2} subg' subd' g f2) s

  liftS : {x : Kind} -> {env : Sub a a' d} -> Sub2 env ctx ctx' dl -> Sub2 env (x :: ctx) (x :: ctx') dl 
  liftS {x=Set} f Here = Left $ VarP Here 
  liftS {x=Op} f Here = Right $ CoVarN Here 
  liftS  f (There y) = case f y of 
    (Left x)  => Left  $ bindValue (Env2 {env = TVar, stk = TCoVar} Id Id (Left . VarP . There) (Left . CoVarP)) x
    (Right x) => Right $ bindTermN (Env2 {env = TVar, stk = TCoVar} Id Id (Right . CoVarN . There) (Right . VarN)) x

  liftC : {x : Kind} -> {stk : Stk _ _ _} -> Stk2 stk g ctx ctx' -> Stk2 stk g (x :: ctx) (x :: ctx')
  liftC {x=Set} f Here = Left $ CoVarP Here 
  liftC {x=Op}  f Here = Right $ VarN Here
  liftC f (There y) = case f y of 
    (Left x)  => Left  $ bindCoTermP (Env2 {env = TVar, stk = TCoVar} Id Id (Left . VarP) (Left . CoVarP . There)) x
    (Right x) => Right $ bindStack (Env2 {env = TVar, stk = TCoVar} Id Id (Right . CoVarN) (Right . VarN . There)) x
  
  liftSK  : {env : Sub a a' d} -> Sub2 env g g' dl -> Sub2 (liftS env) (x ::: g) (x ::: g') dl
  liftSK f (ThereK x) = case f x of 
    (Left x) => Left $ bindValue (Env2 {env = TVar . There, stk = TCoVar} (ConsK Id) Id (Left . VarP . ThereK) (Left . CoVarP)) x
    (Right x) => Right $ bindTermN (Env2 {env = TVar . There, stk = TCoVar} (ConsK Id) Id (Right . CoVarN . ThereK) (Right . VarN)) x

  liftCK : {stk : Stk _ _ _} -> Stk2 stk gr d d' -> Stk2 (liftC stk) gr (x ::: d) (x ::: d') 
  liftCK f (ThereK x) = case f x of
    (Left x) => Left $ bindCoTermP (Env2 {env = TVar, stk = TCoVar . There} Id (ConsK Id) (Left . VarP) (Left . CoVarP . ThereK)) x
    (Right x) => Right $ bindStack (Env2 {env = TVar, stk = TCoVar . There} Id (ConsK Id) (Right . CoVarN) (Right . VarN . ThereK)) x

  extr2 : {k : Kind} -> BiEnv2 env g g' d d' -> BiEnv2 env g g' (k :: d) (k :: d')
  extr2 (Env2 {stk} x y g f1) = Env2 x (Cons y) g (liftC {stk} f1)

  extl2 : {k : Kind} -> BiEnv2 env g g' d d' -> BiEnv2 env (k :: g) (k :: g') d d'
  extl2 (Env2 {env} x y g f1) = Env2 (Cons x) y (liftS {env} g) f1 

  extlk : {k : Kind} -> BiEnv2 env g g' d d' -> BiEnv2 (extl env) (k ::: g) (k ::: g') d d'
  extlk (Env2 {env} x y g f1) = Env2 (ConsK x) y (liftSK {env} g) f1 

  extrk : {k : Kind} -> BiEnv2 env g g' d d' -> BiEnv2 (extr env) g g' (k ::: d) (k ::: d')
  extrk (Env2 {stk} x y g f1) = Env2 x (ConsK y) g (liftCK {stk} f1) 

  bind2 : {env : BiEnv a a' b b'} -> BiEnv2 env g g' d d' -> Cmd g d -> Cmd g' d'
  bind2 env2 (C x y) = C (bindTermP env2 x) (bindCoTermP env2 y)
  bind2 env2 (COp x y) = COp (bindTermN env2 x) (bindCoTermN env2 y)
  bind2 env2 (Let c f) = bind2 (kl2 f env2) c

  bindValue : {env : BiEnv a a' b b'} -> BiEnv2 env g g' d d' -> Value g k d -> Value g' k d'
  bindValue (Env2 subg subd f f1) (VarP x) = believe_me $ f x -- TODO: terrible hack
  bindValue {env} env2 (Pair x y) = Pair (bindValue env2 x) (bindValue env2 y)
  bindValue {env} env2 (Inl x)    = Inl $ bindValue env2 x 
  bindValue {env} env2 (Inr x)    = Inr $ bindValue env2 x 
  bindValue {env} env2 (In x)     = In $ bindValue env2 x 
  bindValue {env} env2 Triv       = Triv
  bindValue {env} env2 (Pack a x) = Pack (bind env a) (bindValue env2 x)
  bindValue {env} env2 (LamP tya tyb x) = 
    LamP (bind env tya) (bind env tyb) $ bind2 (extl2 $ extr2 env2) x 
  bindValue env2 (NotNR x) = NotNR $ bindStack env2 x 
  bindValue env2 (DownR x) = DownR $ bindTermN env2 x  

  bindTermP : {env : BiEnv a a' b b'} -> BiEnv2 env g g' d d' -> TermP g k d -> TermP g' k d'
  bindTermP {env} env2 (Val x) = Val $ bindValue env2 x
  bindTermP {env} env2 (Mu a x) = Mu (bind env a) (bind2 (extr2 env2) x)

  bindCoTermP : {env : BiEnv a a' b b'} -> BiEnv2 env g g' d d' -> CoTermP g k d -> CoTermP g' k d'
  bindCoTermP (Env2 subg subd f f1) (CoVarP x) = believe_me $ f1 x -- TODO: terrible hack
  bindCoTermP {env} env2 (MatS x y z w) = MatS (bind env x) (bind env y) (bind2 (extl2 env2) z) (bind2 (extl2 env2) w)
  bindCoTermP {env} env2 (Out f x)      = Out (bind (extl env) f) (bind2 (extl2 env2) x) 
  bindCoTermP {env} env2 (Unpack f x)   = Unpack (bind (extl env) f) $ bind2 (extl2 $ extlk env2) x
  bindCoTermP {env} env2 (Mut a x)      = Mut (bind env a) $ bind2 (extl2 env2) x
  bindCoTermP {env} env2 (MatP x y z)   = MatP (bind env x) (bind env y) (bind2 (extl2 (extl2 env2)) z)
  bindCoTermP {env} env2 (AppP x y)     = AppP (bindValue env2 x) (bindCoTermP env2 y)
  bindCoTermP {env} env2 (MatNegL x y) = MatNegL (bind env x) (bind2 (extr2 env2) y) 
  bindCoTermP {env} env2 (MatDown x y) = MatDown (bind env x) (bind2 (extl2 env2) y)

  bindStack : {env : BiEnv a a' b b'} -> BiEnv2 env g g' d d' -> Stack g k d -> Stack g' k d'
  bindStack (Env2 subg subd f f1) (VarN x) = believe_me $ f1 x -- TODO: terrible hack
  bindStack {env} env2 (Para x y) = Para (bindStack env2 x) (bindStack env2 y)
  bindStack {env} env2 (Fst x)    = Fst $ bindStack env2 x 
  bindStack {env} env2 (Snd x)    = Snd $ bindStack env2 x 
  bindStack {env} env2 (OutN x)   = OutN $ bindStack env2 x 
  bindStack {env} env2 Empty      = Empty
  bindStack {env} env2 (TLam a x) = TLam (bind env a) (bindStack env2 x)
  bindStack {env} env2 (AppN x y) = AppN (bindTermN env2 x) (bindStack env2 y)
  bindStack {env} env2 (NotPL x)  = NotPL $ bindValue env2 x  
  bindStack {env} env2 (UpL x)    = UpL $ bindCoTermP env2 x 

  bindCoTermN : {env : BiEnv a a' b b'} -> BiEnv2 env g g' d d' -> CoTermN g k d -> CoTermN g' k d'
  bindCoTermN {env} env2 (Stk x) = Stk $ bindStack env2 x
  bindCoTermN {env} env2 (MuN a x) = MuN (bind env a) (bind2 (extl2 env2) x)

  bindTermN : {env : BiEnv a a' b b'} -> BiEnv2 env g g' d d' -> TermN g k d -> TermN g' k d'
  bindTermN (Env2 subg subd f f1) (CoVarN x) = believe_me $ f x -- TODO: terrible hack
  bindTermN {env} env2 (MatR x y z w)   = MatR (bind env x) (bind env y) (bind2 (extr2 env2) z) (bind2 (extr2 env2) w)
  bindTermN {env} env2 (InN f x)        = InN (bind (extr env) f) (bind2 (extr2 env2) x) 
  bindTermN {env} env2 (RTLam f x)      = RTLam (bind (extr env) f) $ bind2 (extr2 $ extrk env2) x
  bindTermN {env} env2 (MutN a x)       = MutN (bind env a) $ bind2 (extr2 env2) x
  bindTermN {env} env2 (MatPar x y z)   = MatPar (bind env x) (bind env y) (bind2 (extr2 (extr2 env2)) z)
  bindTermN {env} env2 (LamN tya tyb x) = 
    LamN (bind env tya) (bind env tyb) $ bind2 (extl2 $ extr2 env2) x 
  bindTermN {env} env2 (MatNegR x y)   = MatNegR (bind env x) $ bind2 (extl2 env2) y 
  bindTermN {env} env2 (MatUp x y)     = MatUp   (bind env x) $ bind2 (extr2 env2) y 
  
coenv1 : CoTermP g Set d -> BiEnv2 IdEnv g g (Set :: d) d

env1 : Value g Set d -> BiEnv2 IdEnv (Set :: g) g d d

reduce : Cmd g d -> Run (Cmd g d)
reduce (Let c env2)                      = Ok $ bind2 env2 c  
reduce (C (Mu _ c) e)                    = Ok $ Let c (coenv1 e)  
--reduce (C (Val (FixV t c)) co)           = Ok $ bisubst c (FixV t c) co 
reduce (C (Val v) (Mut _ c))             = Ok $ Let c (env1 v)
reduce (C (Val (In v)) (Out f c))        = Ok $ Let c (env1 v)
reduce (C (Val (Pack a v)) (Unpack f c)) = Ok $ Let c (?envs a v) 
reduce (C (Val (LamP a b c)) (AppP t e)) = Ok $ Let c (?bienv t e) 
reduce (C (Val (Inl v)) (MatS _ _ l _))  = Ok $ Let l (env1 v)
reduce (C (Val (Inr v)) (MatS _ _ _ r))  = Ok $ Let r (env1 v)
reduce (C (Val (Pair t u)) (MatP _ _ c)) = Ok $ Let c (?env2 t u) 
reduce (COp t (MuN _ c))          = Ok $ Let c (?e1 t)
reduce (COp (MutN _ c) (Stk s)) = Ok $ Let c (?envs2 s)
reduce (COp (MatR _ _ c _) (Stk (Fst x)))    = Ok $ Let c ?xxxa
reduce (COp (MatR _ _ _ c) (Stk (Snd x)))    = Ok $ Let c ?xxxb
reduce (COp (MatPar _ _ c) (Stk (Para x y))) = Ok $ Let c ?xxxcs
reduce (COp (RTLam f c) (Stk (TLam a x)))    = Ok $ Let c ?xxxd 
reduce (COp (InN f c) (Stk (OutN s)))        = Ok $ Let c ?xxxe 
reduce (COp (LamN _ _ c) (Stk (AppN t s)))   = Ok $ Let c ?xxxf
reduce (COp (MatNegR _ c) (Stk (NotPL s)))   = Ok $ Let c ?wh_13
reduce (COp (MatUp _ c) (Stk (UpL s)))       = Ok $ Let c ?wh_15
reduce (COp c (MuN a x)) = ?wh_1
reduce _ = Stop
