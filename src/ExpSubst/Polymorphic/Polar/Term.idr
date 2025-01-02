module ExpSubst.Polymorphic.Polar.Term

import ExpSubst.Polymorphic.Polar.Ty

import Ctxs.Ctx1
import Ctxs.SubList 
import Ctxs.Run 

%hide Data.List1.infixr.(:::)

public export
Ctx : List (Name, Kind) -> Type 
Ctx = Ctx1 (Name, Kind) 

data Map1 : {ks : List (a, b)} -> a -> b -> Ctx1 (a, b) ks -> Type where 
  Here   : Map1 a b ((a, b) :: ks)
  There  : Map1 a b ks -> Map1 a b (k :: ks)
  ThereK : Map1 a b ks -> Map1 a b (k::: ks)

mutual
  public export
  data Cmd : Ctx ls -> Ctx rs -> Type where
    C   : TermP g Set d -> CoTermP g Set d -> Cmd g d
    COp : TermN g Op d -> CoTermN g Op d -> Cmd g d
    Let : {bienv : BiEnv n n' m m'} -> Cmd g d -> BiEnv2 bienv g g' d d' -> Cmd g' d'

  public export
  data TermP : Ctx ls -> Kind -> Ctx rs -> Type where 
    Val : Value g Set d -> TermP g Set d 
    Mu  : (s : String) -> (a : Ty ls Set rs) -> Cmd {ls=ls, rs=rs} g ((s, Set) :: d) -> TermP g Set d

  public export
  data Value : Ctx ls -> Kind -> Ctx rs -> Type where 
    -- TODO: `k` in practice should always be Set
    VarP : {s : String} -> Map1 {ks} s k g -> Value {ls=ks, rs} g Set d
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
    LamP : (sa, sb : String) -> (a : Ty ls Op rs) -> (b : Ty ls Set rs) 
      -> Cmd {ls=ls, rs=rs} ((sa, Op) :: g) ((sb, Set) :: d) -> Value g Set d

  public export
  data CoTermP : Ctx ls -> Kind -> Ctx rs -> Type where 
    -- TODO: `k` in practice should always be Set
    CoVarP  : {s : String} -> Map1 {ks} s k d -> CoTermP {ls, rs=ks} g Set d
    Mut     : (s : Name) -> (a : Ty ls Set rs) -> Cmd {ls=ls, rs=rs} ((s, Set)::g) d       -> CoTermP  g Set d
    MatP    : (sa, sb : Name) -> (a, b : Ty ls Set rs) -> Cmd {ls=ls, rs=rs} ((sa, Set)::(sb, Set)::g) d  -> CoTermP  g Set d
    MatS    : (sa, sb : Name) -> (a, b : Ty ls Set rs) -> Cmd {ls=ls, rs=rs} ((sa, Set)::g) d       -> Cmd {ls=ls, rs=rs} ((sb, Set)::g) d -> CoTermP g Set d
    MatNegL : (s : Name) -> (a : Ty ls Op rs) -> Cmd {ls=ls, rs=rs} g ((s, Op)::d)        -> CoTermP  g Set d -- (NotN a) 
    MatDown : (s : Name) -> (a : Ty ls Op rs) -> Cmd {ls=ls, rs=rs} ((s, Op)::g) d        -> CoTermP  g Set d -- (Down a)
    Unpack  : (sf, k : String) -> (f : Ty ((k, Set) :: ls) Set rs) -> Cmd  {ls=(k, Set)::ls, rs=rs} ((sf, Set) :: (k, Set) ::: g) d -> CoTermP g Set d 
    Out     : (sf, k : String) -> (f : Ty ((k, Set) :: ls) Set rs) -> Cmd {ls=ls, rs=rs} ((sf, Set) :: g) d -> CoTermP g Set d -- (Fix f)
    -- Temp
    AppP  : Value g k d -> CoTermP g k d -> CoTermP g k d

  public export
  data TermN : Ctx ls -> Kind -> Ctx rs -> Type where 
    -- TODO: `k` in practice should always be Op
    CoVarN  : {s : String} -> Map1 {ks} s k g -> TermN {ls=ks, rs} g Op d
    MutN : (s : Name) -> (a : Ty ls Op rs) -> Cmd {ls=ls, rs=rs} g ((s, Op)::d) -> TermN g Op d
    MatR   : (sa, sb : Name) -> (a, b : Ty ls Op rs) -> Cmd {ls=ls, rs=rs} g ((sa, Op)::d) -> Cmd  g ((sb, Op)::d) -> TermN g Op d  
    MatPar : (sa, sb : Name) -> (a, b : Ty ls Op rs) -> Cmd {ls=ls, rs=rs} g ((sa, Op)::(sb, Op)::d) -> TermN  g Op d
    MatNegR : (s : Name) -> (a : Ty ls Set rs) -> Cmd {ls=ls, rs=rs} ((s, Set)::g) d -> TermN g Op d
    MatUp   : (s : Name) -> (a : Ty ls Set rs) -> Cmd {ls=ls, rs=rs} g ((s, Set)::d) -> TermN g Op d
    RTLam : (sf, k : String) -> (f : Ty ls Op ((k, Op) :: rs))
      -> Cmd  {ls=ls, rs=(k, Op) :: rs} g ((sf, Op) :: (k, Op) ::: d) -> TermN  g Op d    
    InN : (sf, k : String) -> (f : Ty ls Op ((k, Op) :: rs)) -> Cmd  {ls=ls, rs=rs} g ((sf, Op)::d) -> TermN g Op d 

    -- Temp. Should this be a TermN or a Stack
    LamN : (sa, sb : String) -> (a : Ty ls Set rs) -> (b : Ty ls Op rs)  
      -> Cmd  {ls=ls, rs=rs} ((sa, Set)::g) ((sb, Op)::d) -> TermN g Op d

  public export
  data Stack : Ctx ls -> Kind -> Ctx rs -> Type where 
    -- TODO: `k` in practice should always be Op
    VarN  : {s : String} -> Map1 {ks} s k d -> Stack {ls, rs=ks} g Op d
    Empty  : Stack g Op d
    Fst    : Stack g Op d -> Stack g Op d 
    Snd    : Stack g Op d -> Stack g Op d 
    Para   : Stack g Op d -> Stack g Op d -> Stack g Op d
    NotPL  : Value g Set d -> Stack g Op d
    UpL    : CoTermP g Set d -> Stack g Op d
    TLam   : (a : Ty ls Op rs) -> --{f : Ty (s :: ks) k} 
      Stack {ls=ls, rs=rs} g Op d  -> Stack g Op d
    OutN   :  Stack g Op d -> Stack g Op d

    -- Temp
    AppN  : TermN g k d -> Stack g k d  -> Stack g k d

  public export
  data CoTermN : Ctx ls -> Kind -> Ctx rs -> Type where 
    Stk : Stack g Op d  -> CoTermN g Op d 
    MuN   : (s : String) -> (a : Ty ls Op rs) -> Cmd {ls=ls, rs=rs} ((s, Op) :: g) d -> CoTermN g Op d

  0 Sub2 : {a, a', c : Ctx} -> Sub a a' d -> Ctx a -> Ctx a' -> Ctx c -> Type 
  Sub2 s g g' d = {s : String} -> {0 k : Kind} -> Map1 s k g -> Either (Value g' Set d) (TermN g' Op d)
--    forall k . Elem1 k g -> Either (Value g' Set d) (TermN g' Op d)

  0 Stk2 : {a, b, b' : Ctx} -> Stk a b b' -> Ctx a -> Ctx b -> Ctx b' -> Type 
  Stk2 s g d d' = {s : String} -> {0 k : Kind} -> Map1 s k d -> Either (CoTermP g Set d') (Stack g Op d')
-- forall k . Elem1 k d -> Either (CoTermP g Set d') (Stack g Op d')

  data BiEnv2 : BiEnv a a' b b' -> Ctx a -> Ctx a' -> Ctx b -> Ctx b' -> Type where 
    Env2 : {suba : IsSubList al a'} -> {subb : IsSubList br b'} -> {env : Sub a a' br} 
      -> {stk : Stk al b b'} 
      -> IsSubCtx1 suba gr g' -> IsSubCtx1 subb dl d' -> Sub2 env g g' dl -> Stk2 stk gr d d' 
      -> BiEnv2 (Env suba subb env stk) g g' d d' 

actsK' : IsSubCtx1 subb dl d -> Map1 s k dl -> Map1 s k d
actsK' Id y = y
actsK' (Cons x) y = There $ actsK' x y
actsK' (ConsK x) y = ThereK $ actsK' x y

mutual 
  kl2 : BiEnv2 e1 x g y d -> BiEnv2 e2 g g' d d' -> BiEnv2 (kl e1 e2) x g' y d'
  kl2 (Env2 {env=sub1, suba, subb, stk=stk1} subg subd f f1) (Env2 {env=sub2, stk} subg' subd' g g1) = 
    Env2 {suba=Id, subb=Id} Id Id 
      (kl2v {sub1, sub2, stk = stk . acts' subb} subg' subd' (g1 . actsK' subd) f g) 
      (kl2c {sub = sub2 . acts' suba, stk1, stk2=stk} subg' subd' (g . actsK' subg) f1 g1)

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

  liftS : {n : String} -> {x : Kind} -> {env : Sub a a' d} -> Sub2 env ctx ctx' dl -> Sub2 env ((n, x) :: ctx) ((n, x) :: ctx') dl 
  liftS {x=Set} f Here = Left $ VarP Here 
  liftS {x=Op} f Here = Right $ CoVarN Here 
  liftS f (There y) = case f y of 
    (Left x)  => Left  $ bindValue (Env2 {env = TVar, stk = TCoVar} Id Id (Left . VarP . There) (Left . CoVarP)) x
    (Right x) => Right $ bindTermN (Env2 {env = TVar, stk = TCoVar} Id Id (Right . CoVarN . There) (Right . VarN)) x

  liftC : {n : String} -> {x : Kind} -> {stk : Stk _ _ _} -> Stk2 stk g ctx ctx' -> Stk2 stk g ((n, x) :: ctx) ((n, x) :: ctx')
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

  extr2 : {s : String} -> {k : Kind} -> BiEnv2 env g g' d d' -> BiEnv2 env g g' ((s, k) :: d) ((s, k) :: d')
  extr2 (Env2 {stk} x y g f1) = Env2 x (Cons y) g (liftC {stk} f1)

  extl2 : {s : String} -> {k : Kind} -> BiEnv2 env g g' d d' -> BiEnv2 env ((s, k) :: g) ((s, k) :: g') d d'
  extl2 (Env2 {env} x y g f1) = Env2 (Cons x) y (liftS {env} g) f1 

  extlk : {s : String} -> {k : Kind} -> BiEnv2 env g g' d d' -> BiEnv2 (extl env) ((s, k) ::: g) ((s, k) ::: g') d d'
  extlk (Env2 {env} x y g f1) = Env2 (ConsK x) y (liftSK {env} g) f1 

  extrk : {s : String} -> {k : Kind} -> BiEnv2 env g g' d d' -> BiEnv2 (extr env) g g' ((s, k) ::: d) ((s, k) ::: d')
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
  bindValue {env} env2 (LamP sa sb tya tyb x) = 
    LamP sa sb (bind env tya) (bind env tyb) $ bind2 (extl2 $ extr2 env2) x 
  bindValue env2 (NotNR x) = NotNR $ bindStack env2 x 
  bindValue env2 (DownR x) = DownR $ bindTermN env2 x  

  bindTermP : {env : BiEnv a a' b b'} -> BiEnv2 env g g' d d' -> TermP g k d -> TermP g' k d'
  bindTermP {env} env2 (Val x) = Val $ bindValue env2 x
  bindTermP {env} env2 (Mu s a x) = Mu s (bind env a) (bind2 (extr2 env2) x)

  bindCoTermP : {env : BiEnv a a' b b'} -> BiEnv2 env g g' d d' -> CoTermP g k d -> CoTermP g' k d'
  bindCoTermP (Env2 subg subd f f1) (CoVarP x) = believe_me $ f1 x -- TODO: terrible hack
  bindCoTermP {env} env2 (MatS sx sy x y z w) = MatS sx sy (bind env x) (bind env y) (bind2 (extl2 env2) z) (bind2 (extl2 env2) w)
  bindCoTermP {env} env2 (Out sf sk f x)   = Out sf sk (bind (extl env) f) (bind2 (extl2 env2) x) 
  bindCoTermP {env} env2 (Unpack sf sk f x)   = Unpack sf sk (bind (extl env) f) $ bind2 (extl2 $ extlk env2) x
  bindCoTermP {env} env2 (Mut sa a x)      = Mut sa (bind env a) $ bind2 (extl2 env2) x
  bindCoTermP {env} env2 (MatP sx sy x y z)   = MatP sx sy (bind env x) (bind env y) (bind2 (extl2 (extl2 env2)) z)
  bindCoTermP {env} env2 (AppP x y)     = AppP (bindValue env2 x) (bindCoTermP env2 y)
  bindCoTermP {env} env2 (MatNegL sx x y)  = MatNegL sx (bind env x) (bind2 (extr2 env2) y) 
  bindCoTermP {env} env2 (MatDown sx x y)  = MatDown sx (bind env x) (bind2 (extl2 env2) y)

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
  bindCoTermN {env} env2 (MuN sa a x) = MuN sa (bind env a) (bind2 (extl2 env2) x)

  bindTermN : {env : BiEnv a a' b b'} -> BiEnv2 env g g' d d' -> TermN g k d -> TermN g' k d'
  bindTermN (Env2 subg subd f f1) (CoVarN x) = believe_me $ f x -- TODO: terrible hack
  bindTermN {env} env2 (MatR sx sy x y z w)   = MatR sx sy (bind env x) (bind env y) (bind2 (extr2 env2) z) (bind2 (extr2 env2) w)
  bindTermN {env} env2 (InN sf sk f x)        = InN sf sk (bind (extr env) f) (bind2 (extr2 env2) x) 
  bindTermN {env} env2 (RTLam sf sk f x)      = RTLam sf sk (bind (extr env) f) $ bind2 (extr2 $ extrk env2) x
  bindTermN {env} env2 (MutN sa a x)       = MutN sa (bind env a) $ bind2 (extr2 env2) x
  bindTermN {env} env2 (MatPar sx sy x y z)   = MatPar sx sy (bind env x) (bind env y) (bind2 (extr2 (extr2 env2)) z)
  bindTermN {env} env2 (LamN sa sb tya tyb x) = 
    LamN sa sb (bind env tya) (bind env tyb) $ bind2 (extl2 $ extr2 env2) x 
  bindTermN {env} env2 (MatNegR sx x y)   = MatNegR sx (bind env x) $ bind2 (extl2 env2) y 
  bindTermN {env} env2 (MatUp sx x y)     = MatUp sx (bind env x) $ bind2 (extr2 env2) y 
  
coenv1 : CoTermP g Set d -> BiEnv2 IdEnv g g ((s, Set) :: d) d

env1 : Value g Set d -> BiEnv2 IdEnv ((s, Set) :: g) g d d

reduce : Cmd g d -> Run (Cmd g d)
reduce (Let c env2)                      = Ok $ bind2 env2 c  
reduce (C (Mu _ _ c) e)                    = Ok $ Let c (coenv1 e)  
--reduce (C (Val (FixV t c)) co)           = Ok $ bisubst c (FixV t c) co 
reduce (C (Val v) (Mut _ _ c))             = Ok $ Let c (env1 v)
reduce (C (Val (In v)) (Out _ _ f c))        = Ok $ Let c (env1 v)
reduce (C (Val (Pack a v)) (Unpack _ _ f c)) = Ok $ Let c (?envs a v) 
reduce (C (Val (LamP _ _ a b c)) (AppP t e)) = Ok $ Let c (?bienv t e) 
reduce (C (Val (Inl v)) (MatS _ _ _ _ l _))  = Ok $ Let l (env1 v)
reduce (C (Val (Inr v)) (MatS _ _ _ _ _ r))  = Ok $ Let r (env1 v)
reduce (C (Val (Pair t u)) (MatP _ _ _ _ c)) = Ok $ Let c (?env2 t u) 
reduce (COp t (MuN _ _ c))          = Ok $ Let c (?e1 t)
reduce (COp (MutN _ _ c) (Stk s)) = Ok $ Let c (?envs2 s)
reduce (COp (MatR _ _ _ _ c _) (Stk (Fst x)))    = Ok $ Let c ?xxxa
reduce (COp (MatR _ _ _ _ _ c) (Stk (Snd x)))    = Ok $ Let c ?xxxb
reduce (COp (MatPar _ _  _ _ c) (Stk (Para x y))) = Ok $ Let c ?xxxcs
reduce (COp (RTLam _ _ f c) (Stk (TLam a x)))    = Ok $ Let c ?xxxd 
reduce (COp (InN _ _ f c) (Stk (OutN s)))        = Ok $ Let c ?xxxe 
reduce (COp (LamN _ _  _ _ c) (Stk (AppN t s)))   = Ok $ Let c ?xxxf
reduce (COp (MatNegR _ _ c) (Stk (NotPL s)))   = Ok $ Let c ?wh_13
reduce (COp (MatUp _ _ c) (Stk (UpL s)))       = Ok $ Let c ?wh_15
reduce (COp c (MuN _ a x)) = ?wh_1
reduce _ = Stop
