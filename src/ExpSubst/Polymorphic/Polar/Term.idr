module ExpSubst.Polymorphic.Polar.Term

import ExpSubst.Polymorphic.Polar.Ty
import ExpSubst.Polymorphic.Polar.Kind
import ExpSubst.Polymorphic.Polar.Raw
import ExpSubst.Polymorphic.Polar.Ctx

import Ctxs.Ctx1
import Ctxs.SubList
import Ctxs.Run
import Decidable.Equality
import Data.List.Elem

%hide Data.List1.infixr.(:::)

mutual
  public export
  data Cmd : (k : Kind) -> Ctx1 ls -> Ctx1 rs -> Type where
    C   : {k : Kind} -> Term g k d -> Match g k d -> Cmd k g d
    Let : {k : Kind} -> {bienv : BiEnv n n' m m'} -> Cmd k g d -> BiEnv2 bienv g g' d d' -> Cmd k g' d'

  public export
  data Term : Ctx1 ls -> Kind -> Ctx1 rs -> Type where
    Val : Value g k d -> Term g k d
    Mu  : (s : String) -> (a : Ty ls k rs) -> Cmd k {ls=ls, rs=rs} g ((s, k) :: d) -> Term g k d

  public export
  data Value : Ctx1 ls -> Kind -> Ctx1 rs -> Type where
    Var : {s : String} -> Map1 {ks} s k g -> Value {ls=ks, rs} g k d
    Pair  : Value g k d -> Value g k d -> Value g k d
    Inl   : Value g k d -> Value g k d
    Inr   : Value g k d -> Value g k d
    Triv  : Value g k d
    Neg  : {op : Kind} -> Dual op k -> Value g op d -> Value g k d
    Down : {op : Kind} -> Dual op k -> Match g op d -> Value g k d
    Pack  : (a : Ty ls k rs) ->
      Value {ls=ls, rs=rs} g k d -> Value g k d
    In   :  Value g k d -> Value g k d

  public export
  data Match : Ctx1 ls -> Kind -> Ctx1 rs -> Type where
    CoVar  : {s : String} -> Map1 {ks} s k d -> Match {ls, rs=ks} g k d
    Mut     : (s : Name) -> (a : Ty ls k rs) -> Cmd k {ls=ls, rs=rs} ((s, k)::g) d       -> Match  g k d
    MatP    : (sa, sb : Name) -> (a, b : Ty ls k rs) -> Cmd k {ls=ls, rs=rs} ((sa, k)::(sb, k)::g) d  -> Match g k d
    MatS    : (sa, sb : Name) -> (a, b : Ty ls k rs) -> Cmd k {ls=ls, rs=rs} ((sa, k)::g) d       -> Cmd k {ls=ls, rs=rs} ((sb, k)::g) d -> Match g k d
    Unpack  : (sf, k : String) -> (f : Ty ((k, s) :: ls) s rs) -> Cmd s {ls=(k, s)::ls, rs=rs} ((sf, s) :: (k, s) ::: g) d -> Match g s d
    Out     : (sf, k : String) -> (f : Ty ((k, s) :: ls) s rs) -> Cmd s {ls=ls, rs=rs} ((sf, s) :: g) d -> Match g s d -- (Fix f)
    MatNeg  : {op : Kind} -> Dual op k -> (s : Name) -> (a : Ty ls op rs) -> Cmd op {ls=ls, rs=rs} ((s, op)::g) d -> Match g k d
    MatDown : {op : Kind} -> Dual op k -> (s : Name) -> (a : Ty ls op rs) -> Cmd op {ls=ls, rs=rs} g ((s, op)::d) -> Match g k d

    MatNeg'  : {op : Kind} -> Dual op k -> (s : Name) -> (a : Ty ls op rs) -> Cmd k {ls=ls, rs=rs} ((s, op)::g) d -> Match g k d
    -- ^this is the original rule.

  public export
  0 Sub2 : {a, a', c : Ctx} -> Sub a a' d -> Ctx1 a -> Ctx1 a' -> Ctx1 c -> Type
  Sub2 s g g' d = {s : String} -> {0 k : Kind} -> Map1 s k g -> Value g' k d

  public export
  0 Stk2 : {a, b, b' : Ctx} -> Stk a b b' -> Ctx1 a -> Ctx1 b -> Ctx1 b' -> Type
  Stk2 s g d d' = {s : String} -> {0 k : Kind} -> Map1 s k d -> Match g k d'

  public export
  data BiEnv2 : BiEnv a a' b b' -> Ctx1 a -> Ctx1 a' -> Ctx1 b -> Ctx1 b' -> Type where
    Env2 : {suba : IsSubList al a'} -> {subb : IsSubList br b'}
      -> {env : Sub a a' br} -> {stk : Stk al b b'}
      -> IsSubCtx1 suba gr g' -> IsSubCtx1 subb dl d' -> Sub2 env g g' dl -> Stk2 stk gr d d'
      -> BiEnv2 (Env suba subb env stk) g g' d d'

mutual
  forgetCmd : Cmd k g d -> Cmd k
  forgetCmd (C x y) = C (forgetTerm x) (forgetMatch y)
  forgetCmd (Let x y) = forgetCmd x -- TODO: env is ignored

  forgetValue : Value g k d -> Value k
  forgetValue (Var {s} x) = Var "tmpV"
  forgetValue (Pair x y) = Pairs $ (forgetValue x :: forgetValue y :: Nil)
  forgetValue (Inl x) = Inl $ forgetValue x
  forgetValue (Inr x) = Inr $ forgetValue x
  forgetValue Triv = Triv
  forgetValue (Neg prf v) = Neg prf $ forgetValue v
  forgetValue (Down prf v) = Down prf $ forgetMatch v
  forgetValue (Pack a x) = Pack (forgetTy a) (forgetValue x)
  forgetValue (In x) = In $ forgetValue x

  forgetTerm : Term g k d -> Term k
  forgetTerm (Val x) = Val $ forgetValue x
  forgetTerm (Mu s a x) = Mu' (s, (forgetTy a)) (forgetCmd x)

  forgetMatch : Match g k d -> CoTerm k
  forgetMatch (CoVar {s} x)        = CoVar "tmpV"
  forgetMatch (Mut s a x)          = Mut (s, forgetTy a) (forgetCmd x)
  forgetMatch (MatP sa sb a b x)   = Split [(sa, forgetTy a), (sb, forgetTy b)] (forgetCmd x)
  forgetMatch (MatS sa sb a b x y) = Case [(sa, forgetTy a, forgetCmd x), (sb, forgetTy b, forgetCmd y)]
  forgetMatch (Unpack sf k f x)  = Unpack  (sf, forgetTy f) k (forgetCmd x)
  forgetMatch (Out sf k f x)     = Out (sf, forgetTy f) k (forgetCmd x)
  forgetMatch (MatNeg x s a y)     = MatNeg x (s, forgetTy a) (forgetCmd y)
  forgetMatch (MatDown x s a y)    = MatDown x (s, forgetTy a) (forgetCmd y)
  forgetMatch (MatNeg' _ _ _ _) = ?forgetMatch_missing_case_1

mutual
  public export
  {k : Kind} -> Show (Cmd k g d) where
    showPrec d c = show $ forgetCmd c

  public export
  {k : Kind} -> Show (Term g k d) where
    showPrec d v = show $ forgetTerm v

  public export
  {k : Kind} -> Show (Value g k d) where
    showPrec d v = show $ forgetValue v

  public export
  {k : Kind} -> Show (Match g k d) where
    showPrec d m = show $ forgetMatch m

  public export
  Show (BiEnv2 env a a' b b') where
    showPrec d e = "Env"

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
  kl2v subg subd g1 f1 f2 a = bindValue (Env2 {env = sub2, stk = stk} subg subd f2 g1) (f1 a)

  kl2c : {s1 : IsSubList ar a'} -> {s2 : IsSubList bl b'} -> {sub : Sub _ _ _} -> {stk1 : Stk _ _ _} -> {stk2 : Stk _ _ _} -> IsSubCtx1 s1 gr g' -> IsSubCtx1 s2 dl d'
    -> Sub2 sub grx g' dl -> Stk2 stk1 grx y d -> Stk2 stk2 gr d d' -> Stk2 (klc s1 s2 sub stk1 stk2) g' y d'
  kl2c subg' subd' g f1 f2 a = bindMatch (Env2 {env = sub, stk = stk2} subg' subd' g f2) (f1 a)

  liftS : {n : String} -> {env : Sub a a' d} -> Sub2 env ctx ctx' dl -> Sub2 env ((n, x) :: ctx) ((n, x) :: ctx') dl
  liftS f Here = Var Here
  liftS f (There y) = bindValue (Env2 {env = TVar, stk = TCoVar} Id Id (Var . There) CoVar) (f y)

  liftC : {n : String} -> {stk : Stk _ _ _} -> Stk2 stk g ctx ctx' -> Stk2 stk g ((n, x) :: ctx) ((n, x) :: ctx')
  liftC f Here = CoVar Here
  liftC f (There y) = bindMatch (Env2 {env = TVar, stk = TCoVar} Id Id Var (CoVar . There)) (f y)

  liftSK  : {env : Sub a a' d} -> Sub2 env g g' dl -> Sub2 (liftS env) (x ::: g) (x ::: g') dl
  liftSK f (ThereK x) = bindValue (Env2 {env = TVar . There, stk = TCoVar} (ConsK Id) Id (Var . ThereK) (CoVar)) (f x)

  liftCK : {stk : Stk _ _ _} -> Stk2 stk gr d d' -> Stk2 (liftC stk) gr (x ::: d) (x ::: d')
  liftCK f (ThereK x) = bindMatch (Env2 {env = TVar, stk = TCoVar . There} Id (ConsK Id) (Var) (CoVar . ThereK)) (f x)

  extr2 : {s : String} -> BiEnv2 env g g' d d' -> BiEnv2 env g g' ((s, k) :: d) ((s, k) :: d')
  extr2 (Env2 {stk} x y g f1) = Env2 x (Cons y) g (liftC {stk} f1)

  extl2 : {s : String} -> BiEnv2 env g g' d d' -> BiEnv2 env ((s, k) :: g) ((s, k) :: g') d d'
  extl2 (Env2 {env} x y g f1) = Env2 (Cons x) y (liftS {env} g) f1

  extlk : {s : String} -> BiEnv2 env g g' d d' -> BiEnv2 (extl env) ((s, k) ::: g) ((s, k) ::: g') d d'
  extlk (Env2 {env} x y g f1) = Env2 (ConsK x) y (liftSK {env} g) f1

  extrk : {s : String} -> BiEnv2 env g g' d d' -> BiEnv2 (extr env) g g' ((s, k) ::: d) ((s, k) ::: d')
  extrk (Env2 {stk} x y g f1) = Env2 x (ConsK y) g (liftCK {stk} f1)

  bind2 : {env : BiEnv a a' b b'} -> BiEnv2 env g g' d d' -> Cmd k g d -> Cmd k g' d'
  bind2 env2 (C x y) = C (bindTerm env2 x) (bindMatch env2 y)
  bind2 env2 (Let c f) = bind2 (kl2 f env2) c

  bindValue : {env : BiEnv a a' b b'} -> BiEnv2 env g g' d d' -> Value g k d -> Value g' k d'
  bindValue (Env2 subg subd f f1) (Var x) = believe_me $ f x -- TODO: terrible hack
  bindValue {env} env2 (Pair x y) = Pair (bindValue env2 x) (bindValue env2 y)
  bindValue {env} env2 (Inl x)    = Inl $ bindValue env2 x
  bindValue {env} env2 (Inr x)    = Inr $ bindValue env2 x
  bindValue {env} env2 (In x)     = In $ bindValue env2 x
  bindValue {env} env2 Triv       = Triv
  bindValue {env} env2 (Pack a x) = Pack (bind env a) (bindValue env2 x)
  bindValue env2 (Neg prf x) = Neg prf $ bindValue env2 x
  bindValue env2 (Down prf x) = Down prf $ bindMatch env2 x

  bindTerm : {env : BiEnv a a' b b'} -> BiEnv2 env g g' d d' -> Term g k d -> Term g' k d'
  bindTerm {env} env2 (Val x) = Val $ bindValue env2 x
  bindTerm {env} env2 (Mu s a x) = Mu s (bind env a) (bind2 (extr2 env2) x)

  bindMatch : {env : BiEnv a a' b b'} -> BiEnv2 env g g' d d' -> Match g k d -> Match g' k d'
  bindMatch (Env2 subg subd f f1) (CoVar x)  = believe_me $ f1 x -- TODO: terrible hack
  bindMatch {env} env2 (MatS sx sy x y z w)  = MatS sx sy (bind env x) (bind env y) (bind2 (extl2 env2) z) (bind2 (extl2 env2) w)
  bindMatch {env} env2 (Out sf sk f x)       = Out sf sk (bind (extl env) f) (bind2 (extl2 env2) x)
  bindMatch {env} env2 (Unpack sf sk f x)    = Unpack sf sk (bind (extl env) f) $ bind2 (extl2 $ extlk env2) x
  bindMatch {env} env2 (Mut sa a x)          = Mut sa (bind env a) $ bind2 (extl2 env2) x
  bindMatch {env} env2 (MatP sx sy x y z)    = MatP sx sy (bind env x) (bind env y) (bind2 (extl2 (extl2 env2)) z)
  bindMatch {env} env2 (MatNeg prf sx x y)   = MatNeg prf sx (bind env x) (bind2 (extl2 env2) y)
  bindMatch {env} env2 (MatDown prf sx x y)  = MatDown prf sx (bind env x) (bind2 (extr2 env2) y)
  bindMatch (Env2 _ _ _ _) (MatNeg' _ _ _ _) = ?bindMatch_missing_case_1

coenv1 : Match g k d -> BiEnv2 IdEnv g g ((s, k) :: d) d
coenv1 c = Env2 Id Id Var (\case
  Here => c
  There t => CoVar t)

public export
env1 : Value g k d -> BiEnv2 IdEnv ((s, k) :: g) g d d
env1 c = Env2 Id Id (\case
  Here => c
  There t => Var t) CoVar

env2 : Value g k1 d -> Value g k2 d -> BiEnv2 IdEnv ((n1, k1) :: ((n2, k2) :: g)) g d d
env2 v1 v2 = Env2 Id Id (\case
  Here => v1
  There Here => v2
  (There (There t)) => Var t) CoVar

envTy : (t : Ty a k b) -> Value g k d -> BiEnv2 (Env1 t) ((sf, k) :: ((s, k) ::: g)) g d d
envTy t v = Env2 Id Id (\case
  Here => v
  There (ThereK t) => Var t) CoVar

reduce' : Cmd k g d -> Run2 String (Cmd k g d)
reduce' (C {k = Op} (Val (Neg L n)) (MatNeg' L _ _ c))   = Ok2 $ Let c (env1 n)
reduce' (C {k = Set} (Val (Neg R n)) (MatNeg' R _ _ c))  = Ok2 $ Let c (env1 n)
reduce' _ = Stop2

reduce : Cmd k g d -> Run2 String (k' ** Cmd k' g d)
reduce (Let {k} c env2)                      = Ok2 $ (k ** bind2 env2 c)
reduce (C {k} (Mu _ _ c) e)                           = Ok2 $ (k ** Let c (coenv1 e))
reduce (C {k} (Val v) (Mut _ _ c))                    = Ok2 $ (k ** Let c (env1 v))
reduce (C {k} (Val (In v)) (Out _ _ f c))             = Ok2 $ (k ** Let c (env1 v))
reduce (C {k} (Val (Pack a v)) (Unpack sf ks f c))    = Ok2 $ (k ** Let c (envTy a v))
reduce (C {k} (Val (Inl v)) (MatS _ _ _ _ l _))       = Ok2 $ (k ** Let l (env1 v))
reduce (C {k} (Val (Inr v)) (MatS _ _ _ _ _ r))       = Ok2 $ (k ** Let r (env1 v))
reduce (C {k} (Val (Pair t u)) (MatP _ _ _ _ c))      = Ok2 $ (k ** Let c (env2 t u))
reduce (C {k = Op} (Val (Neg L n)) (MatNeg L _ _ c))  = Ok2 $ (Set ** Let c (env1 n))
reduce (C {k = Set} (Val (Neg R n)) (MatNeg R _ _ c)) = Ok2 $ (Op ** Let c (env1 n))
reduce _ = Stop2

iter4 : (b -> Run2 a b) -> b -> Either a b
iter4 f x = case f x of
  Err a => Left a
  Stop2 => Right x
  Ok2 a => iter4 f a

iterx : {k : Kind} -> (forall k . Cmd k g d -> Run2 String (k' : Kind ** Cmd k' g d))
    -> Cmd k g d -> Either String (k' : Kind ** Cmd k' g d)
iterx f x = case f x of
  (Err a) => Left a
  Stop2 => Right (k ** x)
  (Ok2 (fst ** snd)) => assert_total $ iterx f snd

public export
stepIter : {a, b : Ctx} -> {g : Ctx1 a} -> {d : Ctx1 b} -> {k : Kind} -> Cmd k g d -> Either String (k' ** Cmd k' g d)
stepIter = iterx reduce
