module ExpSubst.Polymorphic.Polar.Ty

import Data.List.Elem 
import Ctxs.SubList 
import Data.Vect 
import Decidable.Equality

public export
Name : Type 
Name = String 

public export
data Kind : Type where 
  Set : Kind 
  Op : Kind 
--  Top : Kind
--  Prod : Kind -> Kind -> Kind

public export
Show Kind where 
  showPrec d Set = "Set"
  showPrec d Op = "Op"
--  showPrec d Top = "Top"

public export
Uninhabited (Set = Op) where
  uninhabited Refl impossible

public export
Uninhabited (Op = Set) where
  uninhabited Refl impossible

--Uninhabited (Top = Set) where
--  uninhabited Refl impossible
--
--Uninhabited (Set = Top) where
--  uninhabited Refl impossible
--
--Uninhabited (Op = Top) where
--  uninhabited Refl impossible
--
--Uninhabited (Top = Op) where
--  uninhabited Refl impossible

public export
DecEq Kind where 
 decEq Set Set = Yes Refl 
 decEq Set Op = No absurd
 decEq Op Set = No absurd
 decEq Op Op = Yes Refl 
-- decEq Top Top = Yes Refl 
-- decEq Top Op = No absurd 
-- decEq Top Set = No absurd 
-- decEq Op Top = No absurd 
-- decEq Set Top = No absurd 
 
public export
data Dual : Kind -> Kind -> Type where
  L : Dual Set Op
  R : Dual Op Set

public export
Ctx : Type 
Ctx = List (Name, Kind) 

public export
Map : a -> b -> List (a, b) -> Type 
Map a b xs = Elem (a, b) xs

mutual
  public export
  data Ty : Ctx -> Kind -> Ctx -> Type where 
    TVar   : {s : String} -> Map s k g -> Ty g k d
    TCoVar : {s : String} -> Map s k d -> Ty g k d 
    Zero   : Ty g k d
    One    : Ty g k d
    NTen : Vect n (Ty g k d) -> Ty g k d 
    Variant : List (String, Ty g k d) -> Ty g k d     
    Mu     : (s : String) -> Ty ((s, Set) :: g) Set d -> Ty g Set d
    Nu     : (s : String) -> Ty g Op ((s, Op) :: d) -> Ty g Op d
    Exists : (s : String) -> Ty ((s, Set) :: g) k d -> Ty g Set d
    Forall : (s : String) -> Ty g k ((s, Op) :: d) -> Ty g Op d
    Bind : Ty g k d -> BiEnv g g' d d' -> Ty g' k d'
    Not : Dual c op -> Ty g c d -> Ty g op d 
    Shift : Dual c op -> Ty g c d -> Ty g op d 

  public export
  0 Sub : Ctx -> Ctx -> Ctx -> Type
  Sub g g' d = {s : String} -> {0 k : Kind} -> Map s k g -> Ty g' k d 

  public export
  0 Stk : Ctx -> Ctx -> Ctx -> Type
  Stk g' d d' =  {s : String} -> {0 k : Kind} -> Map s k d -> Ty g' k d' 

  public export
  data BiEnv : (g, g', d, d' : Ctx) -> Type where
    Env : IsSubList gr g' -> IsSubList dl d' -> Sub g g' dl -> Stk gr d d' -> BiEnv g g' d d' 

mutual
  public export
  Show (Ty g k d) where 
    showPrec d (TVar {s} x) = s 
    showPrec d (TCoVar {s} x) = s 
    showPrec d Zero = "0" 
    showPrec d One = "1" 
    showPrec d (Variant vs) = ?showvar --showPrec d x ++ " + " ++ showPrec d y  
    showPrec d (NTen ns) = ?showten --showPrec d x ++ " * " ++ showPrec d y  
    showPrec d (Mu s x) = "Mu " ++ s ++ " . " ++ showPrec d x 
    showPrec d (Nu s x) = "Nu " ++ s ++ " . " ++ showPrec d x 
    showPrec d (Exists s x) = "∃ " ++ s ++ " . " ++ showPrec d x 
    showPrec d (Bind c env) = "Let " ++ show env ++ " in " ++ showPrec d c  
    showPrec d (NTen tens) = "n-ten " ++ (?mapV  tens)
    showPrec d (Forall _ _) = ?showPrec_missing_case_1
    showPrec d (Not _ _) = ?showPrec_missing_case_2
    showPrec d (Shift _ _) = ?showPrec_missing_case_3

  Show (BiEnv a a' b b') where 
    showPrec d env = "Env"

public export
acts' : IsSubList dl d -> Map s k dl -> Map s k d
acts' Id y = y
acts' (ConsR x) y = There $ acts' x y

mutual
  public export
  kl : BiEnv x g y d -> BiEnv g g' d d' -> BiEnv x g' y d'
  kl (Env subg subd f f1) (Env subg' subd' g g1) = 
    Env Id Id 
    (kle subg' subd' (g1 . acts' subd) f g) 
    (klc subg' subd' (g . acts' subg) f1 g1)

  public export
  kle : IsSubList gr g' -> IsSubList dl d' 
    -> Stk gr suby d' -> Sub x g suby -> Sub g g' dl -> Sub x g' d'
  kle subg subd g1 f1 f2 = \a => bind (Env subg subd f2 g1) (f1 a)
  
  public export
  klc : IsSubList gr g' -> IsSubList dl d' -> Sub grx g' dl -> Stk grx y d -> Stk gr d d' -> Stk g' y d' 
  klc subg' subd' g f1 f2 = \a => bind (Env subg' subd' g f2) (f1 a)

  public export
  liftS : Sub ctx ctx' dl -> Sub (x :: ctx) (x :: ctx') dl 
  liftS f Here = TVar Here 
  liftS f (There y) = bind (Env Id Id (TVar . There) TCoVar) (f y)
  
  public export
  liftC : Stk g ctx ctx' -> Stk g (x :: ctx) (x :: ctx')
  liftC f Here = TCoVar Here  
  liftC f (There y) = bind (Env Id Id TVar (TCoVar . There)) (f y) 

  public export
  extl : BiEnv a a' b b' -> BiEnv (x :: a) (x :: a') b b'
  extl (Env x y g f1) = Env (ConsR x) y (liftS g) f1 

  public export
  extr : BiEnv a a' b b' -> BiEnv a a' (x :: b) (x :: b')
  extr (Env x y g f1) = Env x (ConsR y) g (liftC f1)  

  public export
  bind : BiEnv a a' b b' -> Ty a k b -> Ty a' k b' 
  bind (Env y z f g) (TVar x) = believe_me $ f x   -- TODO: Fix this
  bind (Env y z f g) (TCoVar x) = believe_me $ g x -- TODO: Fix this
  bind env Zero = Zero 
  bind env One = One
  bind env (NTen ns) = ?wh 
  bind env (Variant vs) = ?vv
  bind env (Mu s x) = Mu s $ bind (extl env) x 
  bind env (Exists s x) = Exists s $ bind (extl env) x
  bind env (Bind t f) = bind (kl f env) t
  bind env (Forall s x) = Forall s $ bind (extr env) x
  bind env (Nu s x) = Nu s $ bind (extr env) x 
  bind env (Not _ _) = ?bind_missing_case_1
  bind env (Shift _ _) = ?bind_missing_case_2

public export
IdEnv : BiEnv g g d d 
IdEnv = Env Id Id TVar TCoVar 

public export
Env1 : Ty g k d -> BiEnv ((s, k) :: g) g d d 
Env1 t = Env Id Id (\case 
  Here => t
  There n => TVar n) TCoVar

