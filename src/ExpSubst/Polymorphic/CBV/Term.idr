module ExpSubst.Polymorphic.CBV.Term 

import Ctxs.SubList 
import ExpSubst.Polymorphic.CBV.Ty 
import Ctxs.Run 
import Ctxs.Ctx1 
import Data.List.Elem 
import ExpSubst.Polymorphic.CBV.Raw
import Data.String 
import Data.Vect.Quantifiers
import Data.Vect
import Decidable.Equality 

%hide Data.List1.infixr.(:::)

public export
Ctx : Ctx -> Type 
Ctx = Ctx1 Name

public export
data Scope : Type -> String -> Type where 
  InScope : (v : a) -> (s : String) -> Scope a s 

mapScope : (a -> b) -> Scope a x -> Scope b x
mapScope f (InScope v x) = InScope (f v) x  

mutual
  public export
  data Cmd : Ctx n -> Ctx m -> Type where 
    C : Term g d -> CoTerm g d -> Cmd g d
    Let : {bienv : BiEnv n n' m m'} -> Cmd {n, m} g d -> BiEnv2 bienv g g' d d' -> Cmd {n=n', m=m'} g' d'

  public export
  data Term : Ctx n -> Ctx m -> Type where
    Val  : Value g d -> Term g d
    Mu   : {n : Ctx} -> {g : Ctx n} -> (s : String) -> (a : Ty n m) -> Cmd {n, m} g (s :: d) -> Term g d

  public export
  data Value : Ctx n -> Ctx m -> Type where
    Var : {s : String} -> Elem1 {ks} s g -> Value {n=ks} g d
    In  : Value g d -> Value g d
    Pack  : (a : Ty n m) 
      -> Value {n, m} g d -> Value {n, m} g d
    Lam : (sa, sb : String) -> (a, b : Ty n m) -> Cmd {n, m} (sa :: g) (sb :: d) -> Value g d
    Triv : Value g d
    Pairs : {n : Nat} -> Vect n (Value g d) -> Value g d
    Rec : Value (a::g) d -> Value g d 
    Inj : (s : Name) -> Value g d -> Value g d
--    Inj : {s : Name} -> {ls : List Name} -> Elem s ls -> Value g d -> Value g d

  public export
  data CoTerm : Ctx n -> Ctx m -> Type where
    CoVar : {s : String} -> Elem1 {ks} s d -> CoTerm {m=ks} g d
    Unpack : (sf, k : String) -> (f : Ty (k :: n) m) -> Cmd {n=k::n, m} (sf :: k ::: g) d -> CoTerm {n} g d
    Mut   : (sa : String) -> (a : Ty n m) -> Cmd {n, m} (sa :: g) d -> CoTerm g d
    AppC  : Value g d -> CoTerm g d -> CoTerm g d
    Empty : CoTerm g d
    Out   : {k : String} -> (sf : String) -> (f : Ty (k :: n) m) -> Cmd {n, m} (sf :: g) d -> CoTerm g d
    Iter  : {k : String} -> (sf : String) -> (f : Ty (k :: n) m) -> Cmd {n, m} (sf :: g) d -> CoTerm g d 
    MatchNPair : {ns : Nat} -> {tys : Vect ns String} -> All (Scope (Ty n m)) tys -> Cmd {n, m} (addV tys g) d -> CoTerm {n, m} g d 
--    Case  : (sx, sy  : String) -> (x, y : Ty n m) -> Cmd {n, m} (sx :: g) d -> Cmd (sy :: g) d -> CoTerm g d
    MatchCase : {ls, vs : List Name} -> Cases {n, m} g ls vs d -> CoTerm {n, m} g d
    -- ^ sx : x, sy : y are bound variables, they are not the cases 
    -- I also need to introduce a list of labels, somehow

  0 Sub2 : {a, a', c : Ctx} -> Sub a a' d -> Ctx a -> Ctx a' -> Ctx c -> Type 
  Sub2 s g g' d = {s : String} -> Elem1 s g -> Value g' d

  0 Stk2 : {a, b, b' : Ctx} -> Stk a b b' -> Ctx a -> Ctx b -> Ctx b' -> Type 
  Stk2 s g d d' = {s : String} -> Elem1 s d -> CoTerm g d'

  public export
  data BiEnv2 : BiEnv a a' b b' -> Ctx a -> Ctx a' -> Ctx b -> Ctx b' -> Type where 
    Env2 : {al : Ctx} -> {gr : Ctx al} -> {suba : IsSubList al a'} -> {subb : IsSubList br b'} -> {env : Sub a a' br} 
      -> {stk : Stk al b b'} 
      -> IsSubCtx1 suba gr g' -> IsSubCtx1 subb dl d' -> Sub2 env g g' dl -> Stk2 stk gr d d' 
      -> BiEnv2 (Env suba subb env stk) g g' d d' 

  public export
  data Cases : Ctx n -> (labels, vars : List String) -> Ctx m -> Type where
    None : Cases g [] [] d
    Extend : {var : Name} -> (label : Name) -> Ty n m -> (branch : Cmd (var::g) d)
         ->  (rest  : Cases  g ls vs d)
         ->  Cases {n, m} g (label :: ls) (var :: vars) d
--         -> Cases    g ((label, ty) :: kvs) d

-- Note: Val, Inl are not displayed. 
-- TODO: Need a different Show instance for debugging

mutual
  public export 
  Show (Cmd g d) where 
    showPrec d (C t c) = assert_total $ show t ++ " =: " ++ show c
    showPrec d (Let c env) = assert_total $ "Let " ++ show env ++ " in " ++ show c 

  public export
  Show (Term g d) where 
    showPrec d (Val x) = show x 
    showPrec d (Mu s a x) = "Mu " ++ s ++ " : " ++ show a ++ " " ++ show x 

  public export
  Show (Value g d) where 
    showPrec d (Var {s} x) = s 
    showPrec d (Inj s x) = s ++ " " ++ show x 
    showPrec d (In x) = show x  
    showPrec d (Pack a x) = "pack" 
    showPrec d (Lam sa sb a b x) = "Lam" --show x  
    showPrec d Triv = "Triv"
    showPrec d (Pairs ps) = assert_total $ showVect ps
    showPrec d (Rec _) = "rec"

  public export
  Show (CoTerm g d) where 
    showPrec d (CoVar {s} x) = s 
    showPrec d (MatchCase cs) = ?w0
--    showPrec d (Case sx sy x y z w) = assert_total $  "case " ++ show x ++ " " ++ show y ++ " " ++ show z ++ " " ++ show w
    showPrec d (Out sf f x) = "out "
    showPrec d (Unpack sf k f x) = "Unpack "
    showPrec d (Mut sa a x) = "Mut "
    showPrec d (AppC x y) = show x ++ " . "  ++ show y
    showPrec d Empty = "Empty" 
    showPrec d (Iter _ _ _) = "show for iteration not implemented"
    showPrec d (MatchNPair ms c) = show "show for match pair not implemented"

  public export
  Show (BiEnv2 env a a' b b') where 
    showPrec d e = "Env"

mutual 
  kl2 : {a'' : Ctx} -> {g' : Ctx a''} -> {e1 : BiEnv a a' b b'} -> {e2 : BiEnv a' a'' b' b''} -> BiEnv2 e1 x g y d -> BiEnv2 e2 g g' d d' -> BiEnv2 (kl e1 e2) x g' y d'
  kl2 (Env2 {env=sub1, suba, subb, stk=stk1} subg subd f f1) (Env2 {env=sub2, stk} subg' subd' g g1) = 
    Env2 {suba=Id, subb=Id} Id Id 
      (kl2v {sub1, sub2, stk = stk . acts subb} subg' subd' (g1 . actsK subd) f g) 
      (kl2c {sub = sub2 . acts suba, stk1, stk2=stk} subg' subd' (g . actsK subg) f1 g1)

  kl2v : {a' : Ctx} -> {g' : Ctx a'} -> {ar : Ctx} -> {gr : Ctx ar} -> {s1 : IsSubList ar a'} -> {s2 : IsSubList bl b'} -> {sub1 : Sub _ _ _} -> {sub2 : Sub _ _ _} -> {stk: Stk _ _ _} -> IsSubCtx1 s1 gr g' -> IsSubCtx1 s2 dl d' 
    -> Stk2 stk gr suby d' -> Sub2 sub1 x g suby -> Sub2 sub2 g g' dl -> Sub2 (kle s1 s2 stk sub1 sub2) x g' d'
  kl2v subg subd g1 f1 f2 = \a => bindValue (Env2 {env = sub2, stk = stk} subg subd f2 g1) (f1 a)

  kl2c :  {a' : Ctx} -> {g' : Ctx a'} -> {ar : Ctx} -> {gr : Ctx ar} -> {s1 : IsSubList ar a'} -> {s2 : IsSubList bl b'} -> {sub : Sub _ _ _} -> {stk1 : Stk _ _ _} -> {stk2 : Stk _ _ _} -> IsSubCtx1 s1 gr g' -> IsSubCtx1 s2 dl d' 
    -> Sub2 sub grx g' dl -> Stk2 stk1 grx y d -> Stk2 stk2 gr d d' -> Stk2 (klc s1 s2 sub stk1 stk2) g' y d' 
  kl2c subg' subd' g f1 f2 = \a => bindCoTerm (Env2 {env = sub, stk = stk2} subg' subd' g f2) (f1 a)

  liftS :  {a' : Ctx} -> {ctx' : Ctx a'} -> {n : String} -> {env : Sub a a' d} -> Sub2 env ctx ctx' dl -> Sub2 env (n :: ctx) (n :: ctx') dl 
  liftS f Here = Var Here 
  liftS f (There y) = bindValue (Env2 {env = TVar, stk = TCoVar} Id Id (Var . There) CoVar) (f y)

  liftSK  : {a' : Ctx} -> {g' : Ctx a'} -> {k : String} -> {env : Sub a a' d} -> Sub2 env g g' dl -> Sub2 (liftS env) (k ::: g) (k ::: g') dl
  liftSK f (ThereK x) = bindValue (Env2 {env = TVar . There, stk = TCoVar} (ConsK Id) Id (Var . ThereK) CoVar) (f x)

  liftC : {a : Ctx} -> {g : Ctx a} -> {n : String} -> {stk : Stk a b b'} -> Stk2 stk g ctx ctx' -> Stk2 stk g (n :: ctx) (n :: ctx')
  liftC f Here = CoVar Here  
  liftC f (There y) = bindCoTerm (Env2 {env = TVar, stk = TCoVar} Id Id Var (CoVar . There)) (f y) 

  extl2 : {a' : Ctx} -> {g' : Ctx a'} -> {n : String} -> {bienv : BiEnv a a' b b'} -> BiEnv2 bienv g g' d d' -> BiEnv2 bienv (n :: g) (n :: g') d d'
  extl2 (Env2 {env} x y g f1) = Env2 (Cons x) y (liftS {env} g) f1 

  extr2 : {a' : Ctx} -> {g' : Ctx a'} -> {n : String} -> {bienv : BiEnv a a' b b'} -> BiEnv2 bienv g g' d d' -> BiEnv2 bienv g g' (n :: d) (n :: d')
  extr2 (Env2 {stk, al} x y g f1) = Env2 x (Cons y) g (liftC {stk} f1)  

  extlk : {a' : Ctx} -> {g' : Ctx a'} -> {n : String} -> {bienv : BiEnv a a' b b'} -> BiEnv2 bienv g g' d d' -> BiEnv2 (extl bienv) (n ::: g) (n ::: g') d d'
  extlk (Env2 {env} x y f f1) = Env2 (ConsK x) y (liftSK {env} f) f1

  extN : {tys : Vect ns Name} -> {a' : Ctx} -> {g' : Ctx a'} -> {bienv : BiEnv a a' b b'} -> BiEnv2 bienv g g' d d' -> BiEnv2 bienv (addV tys g) (addV tys g') d d'
  extN {tys = []} env = env 
  extN {tys = (x :: xs)} env = extl2 $ extN {tys=xs} env   

  bind2 : {a' : Ctx} -> {g' : Ctx a'} -> {env : BiEnv a a' b b'} -> BiEnv2 env g g' d d' -> Cmd g d -> Cmd g' d'
  bind2 {env} env2 (C x y) = C (bindTerm env2 x) (bindCoTerm env2 y)
  bind2 {env} env2 (Let c f) = bind2 (kl2 f env2) c

  bindTerm :  {a' : Ctx} -> {g' : Ctx a'} -> {env : BiEnv a a' b b'} -> BiEnv2 env g g' d d' -> Term g d -> Term g' d'
  bindTerm {env} env2 (Val x) = Val $ bindValue env2 x
  bindTerm {env} env2 (Mu s a x) = Mu s (bind env a) (bind2 (extr2 env2) x)

  bindValue :  {a' : Ctx} -> {g' : Ctx a'} -> {env : BiEnv a a' b b'} -> BiEnv2 env g g' d d' -> Value g d -> Value g' d'
  bindValue (Env2 subg subd f f1) (Var x) = believe_me $ f x -- TODO: terrible hack
  bindValue {env} env2 (Inj el x) = Inj el $ bindValue env2 x 
  bindValue {env} env2 (Lam sa sb tya tyb x) = Lam sa sb (bind env tya) (bind env tyb) $ bind2 (extl2 $ extr2 env2) x 
  bindValue {env} env2 (In x) = In $ bindValue env2 x 
  bindValue {env} env2 Triv = Triv
  bindValue {env} env2 (Pack a x) = Pack (bind env a) (bindValue env2 x)
  bindValue {env} env2 (Pairs p) = Pairs $ map (bindValue env2) p
  bindValue {env} env2 (Rec r) = ?bindValue_missing_case_2

  bindCoTerm :  {a' : Ctx} -> {g' : Ctx a'} -> {env : BiEnv a a' b b'} -> BiEnv2 env g g' d d' -> CoTerm g d -> CoTerm g' d'
  bindCoTerm (Env2 subg subd f f1) (CoVar x) = believe_me $ f1 x -- TODO: terrible hack
--  bindCoTerm {env} env2 (Case sx sy x y z w) = Case sx sy (bind env x) (bind env y) (bind2 (extl2 env2) z) (bind2 (extl2 env2) w)
  bindCoTerm {env} env2 (MatchCase cs) = MatchCase $ mapCases cs
    where 
      mapCases : Cases g ls vs d -> Cases g' ls vs d' 
      mapCases None = None
      mapCases (Extend label x branch rest) = Extend label (bind env x) (bind2 (extl2 env2) branch) (mapCases rest)
  bindCoTerm {env} env2 (Out sf f x) = Out sf (bind (extl env) f) (bind2 (extl2 env2) x) 
  bindCoTerm {env} env2 (Unpack sf sk f x) = Unpack sf sk (bind (extl env) f) $ bind2 (extl2 $ extlk env2) x
  bindCoTerm {env} env2 (Mut s a x)      = Mut s (bind env a) $ bind2 (extl2 env2) x
  bindCoTerm {env} env2 (AppC x y)     = AppC (bindValue env2 x) (bindCoTerm env2 y)
  bindCoTerm {env} env2 Empty          = Empty
  bindCoTerm {env} env2 (Iter sf f x)  = Iter sf (bind (extl env) f) (bind2 (extl2 env2) x) 
  bindCoTerm {env} env2 (MatchNPair scs c) = MatchNPair (mapProperty (mapScope $ bind env) scs) (bind2 (extN env2) c)

--  mapCases : (Ty a b -> Ty a' b') -> (Cmd (x::g) d -> Cmd (x::g') d') -> Cases g ls vs d -> Cases g' ls vs d'

public export
idEnv2 : {a : Ctx} -> {g : Ctx a} -> BiEnv2 IdEnv g g d d
idEnv2 = Env2 Id Id Var CoVar 


-- TODO: Needs a version of All for KList
--extEnv : All (Scope (Value ctx' d)) as -> Sub2 TVar ctx ctx' d -> Sub2 TVar (as++ctx) ctx' d
--extEnv [] env t = env t 
--extEnv (x :: y) env Here = x 
--extEnv (x :: y) env (There z) = extEnv y env z  

public export
coenv1 : {a : Ctx} -> {g : Ctx a} -> CoTerm g d -> BiEnv2 IdEnv g g (s :: d) d
coenv1 c = Env2 Id Id Var (\case 
  Here => c
  There t => CoVar t) 

public export
env1 : {a : Ctx} -> {g : Ctx a} -> Value g d -> BiEnv2 IdEnv (s :: g) g d d
env1 c = Env2 Id Id (\case 
  Here => c
  There t => Var t) CoVar 

public export
envTy : {a : Ctx} -> {g : Ctx a} -> (t : Ty a b) -> Value g d -> BiEnv2 (Env1 t) (s :: (k ::: g)) g d d
envTy t v = Env2 Id Id (\case 
  Here => v 
  There (ThereK t) => Var t) CoVar 

public export
bienv : {a : Ctx} -> {g : Ctx a} -> Value g d -> CoTerm g d -> BiEnv2 IdEnv (s1 :: g) g (s2 :: d) d
bienv v c = Env2 Id Id 
  (\case 
    Here => v
    There t => Var t)
  (\case 
    Here => c
    There t => CoVar t) 

public export
env2 : {a : Ctx} -> {g : Ctx a} -> Value g d -> Value g d -> BiEnv2 IdEnv (s1 :: (s2 :: g)) g d d
env2 v1 v2 = Env2 Id Id (\case 
  Here => v1
  There Here => v2
  (There (There t)) => Var t) CoVar 

extEnv : {a, b : Ctx} -> {g : Ctx a} -> {d : Ctx b} -> {ns : Nat} -> {as : Vect ns Name} 
      -> All (Scope (Value g d)) as -> Sub2 {d = b} TVar (addV as g) g d 
extEnv [] t = Var t  
extEnv (InScope v t :: y) Here = v  
extEnv (x :: y) (There z) = extEnv y z

public export
envN : {a, b : Ctx} -> {g : Ctx a} -> {d : Ctx b} -> {ns : Nat} -> {as : Vect ns Name} -> All (Scope (Value g d)) as -> BiEnv2 IdEnv (addV as g) g d d
envN vs = Env2 Id Id (extEnv vs) CoVar 

trans : {tys : Vect ns Name} -> Vect ns (Value g d) -> All (Scope (Ty a m)) tys -> All (Scope (Value g d)) tys
trans [] [] = [] 
trans (v :: xs) ((InScope t n) :: z) = InScope v n :: trans xs z 

findElem : Elem s ls -> Cases g ls vs d -> (a ** Cmd (a :: g) d)
findElem Here (Extend {var} s x branch rest) = (var ** branch) 
findElem (There x) (Extend y yx branch rest) = findElem x rest 

public export
reduce : {a, b : Ctx} -> {g : Ctx a} -> {d : Ctx b} -> Cmd g d -> Run2 String (Cmd g d)
reduce (Let c env2)                      = Ok2 $ bind2 env2 c  
reduce (C (Mu _ _ c) e)                    = Ok2 $ Let c (coenv1 e)  
--reduce (C (Val (FixV t c)) co)           = Ok2 $ bisubst c (FixV t c) co 
reduce (C (Val v) (Mut _  _ c))            = Ok2 $ Let c (env1 v)
reduce (C (Val (Pack a v)) (Unpack _ _ f c)) = Ok2 $ Let c (envTy a v) 
reduce (C (Val (Lam _ _ a b c)) (AppC t e))  = Ok2 $ Let c (bienv t e) 
--reduce (C (Val (Inj prf v)) (Case _ _ _ _ l _))  = Ok2 $ Let l (env1 v)
reduce (C (Val (Inj s v)) (MatchCase {ls} c)) = case isElem s ls of 
  (No con) => Err $ "Case value " ++ s ++ " not found"
  (Yes prf) => let (var ** cmd) = findElem prf c in Ok2 $ Let cmd (env1 v)  
reduce (C (Val (Pairs {n} ps)) (MatchNPair {ns} scs c)) with (decEq ns n)
  reduce (C (Val (Pairs {n = ns} ps)) (MatchNPair {ns} scs c)) | (Yes Refl) = Ok2 $ Let c (envN $ trans ps scs)
  reduce (C (Val (Pairs {n} ps)) (MatchNPair scs c)) | (No contra) = Err "tensor case mismatch " 
reduce (C (Val (In v)) (Out _ f c))     = Ok2 $ Let c (env1 v)
reduce (C (Val (In v)) (Iter _ f c))    = Err "structural recursion is unimplemented"
reduce _ = Stop2 


public export
stepIter : {a, b : Ctx} -> {g : Ctx a} -> {d : Ctx b} -> Cmd g d -> Either String (Cmd g d)
stepIter = iter3 reduce

idCmd : Cmd ["x"] ["y"] 
idCmd = C (Val $ Var Here) (CoVar Here)

exTerm : Value ["x"] []
exTerm = Var Here 
  