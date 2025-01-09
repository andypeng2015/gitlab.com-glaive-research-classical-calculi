module ExpSubst.Polymorphic.CBV.Ty

import Data.List.Elem 
import Ctxs.SubList 
import ExpSubst.Polymorphic.CBV.Raw
import Data.Vect 
import Data.String 

export infixr 5 ~>

public export 
Ctx : Type 
Ctx = List Name 

-- TODO: replace One by NTen []

mutual
  public export
  data Ty : Ctx -> Ctx -> Type where 
    TVar   : {s : Name} -> Elem s g -> Ty g d
    TCoVar : {s : Name} -> Elem s d -> Ty g d
    Zero : Ty g d
    One  : Ty g d
    (~>) : Ty g d -> Ty g d -> Ty g d
    (+)  : Ty g d -> Ty g d -> Ty g d
    NTen : Vect n (Ty g d) -> Ty g d 
    Variant : List (String, Ty g d) -> Ty g d 
    Fix : (s : Name) -> Ty (s::g) d -> Ty g d
    Exists : (s : Name) -> Ty (s::g) d -> Ty g d

    Bind : Ty g d -> BiEnv g g' d d' -> Ty g' d'

--  NTen : List (String, Ty) -> Ty 
--  NSum : List (String, Ty) -> Ty 

  public export
  0 Sub : Ctx -> Ctx -> Ctx -> Type
  Sub g g' d = {s : String} -> Elem s g -> Ty g' d 

  public export
  0 Stk : Ctx -> Ctx -> Ctx -> Type
  Stk g' d d' = {s : String} -> Elem s d -> Ty g' d' 

  public export
  data BiEnv : (g, g', d, d' : Ctx) -> Type where
    Env : IsSubList gr g' -> IsSubList dl d' -> Sub g g' dl -> Stk gr d d' -> BiEnv g g' d d' 

public export
showVect : Show a => Vect n a -> String 
showVect Nil = ""
showVect [a] = show a 
showVect (a::as) = show a ++ " * " ++ showVect as 

mutual
  public export
  Show (Ty g d) where 
    showPrec d (TVar {s} x) = s 
    showPrec d (TCoVar {s} x) = s 
    showPrec d Zero = "0" 
    showPrec d One = "1" 
    showPrec d (x ~> y) = showPrec d x ++ " ~> " ++ showPrec d y 
    showPrec d (x + y) = showPrec d x ++ " + " ++ showPrec d y  
    showPrec d (Fix s x) = "Mu " ++ s ++ " . " ++ showPrec d x 
    showPrec d (Exists s x) = "∃ " ++ s ++ " . " ++ showPrec d x 
    showPrec d (Bind c env) = "Let " ++ show env ++ " in " ++ showPrec d c  
    showPrec d (NTen tens) = assert_total $ showVect tens
    showPrec d (Variant vars) = ?showPrec_missing_case_1

  Show (BiEnv a a' b b') where 
    showPrec d env = "Env"

mutual
  public export
-- TODO: refactor in a nicer way
--  kl : BiEnv x g y d -> BiEnv g g' d d' -> BiEnv x g' y d'
--  kl (Env subg subd f f1) (Env subg' subd' g g1) = 
--    Env Id Id 
--      (bind (Env subg' subd' g (g1 . acts subd)) . f) 
--      (bind (Env subg' subd' (g . acts subg) g1) . f1)

  kl : BiEnv x g y d -> BiEnv g g' d d' -> BiEnv x g' y d'
  kl (Env subg subd f f1) (Env subg' subd' g g1) = 
    Env Id Id 
    (kle subg' subd' (g1 . acts subd) f g) 
    (klc subg' subd' (g . acts subg) f1 g1)

  public export
  kle : IsSubList gr g' -> IsSubList dl d' 
    -> Stk gr suby d' -> Sub x g suby -> Sub g g' dl -> Sub x g' d'
  kle subg subd g1 f1 f2 = \a => bind (Env subg subd f2 g1) (f1 a)
  
  public export
  klc : IsSubList gr g' -> IsSubList dl d' -> Sub grx g' dl -> Stk grx y d -> Stk gr d d' -> Stk g' y d' 
  klc subg' subd' g f1 f2 = \a => bind (Env subg' subd' g f2) (f1 a)

  public export
  liftS : {n : String} -> Sub ctx ctx' dl -> Sub (n :: ctx) (n :: ctx') dl 
  liftS f Here = TVar Here 
  liftS f (There y) = bind (Env Id Id (TVar . There) TCoVar) (f y)
  
  liftC : {n : String} -> Stk g ctx ctx' -> Stk g (n :: ctx) (n :: ctx')
  liftC f Here = TCoVar Here  
  liftC f (There y) = bind (Env Id Id TVar (TCoVar . There)) (f y) 

  public export
  extl : {n : String} -> BiEnv a a' b b' -> BiEnv (n :: a) (n :: a') b b'
  extl  (Env x y g f1) = Env (ConsR x) y (liftS  g) f1 

  extr : {n : String} -> BiEnv a a' b b' -> BiEnv a a' (n :: b) (n :: b')
  extr (Env x y g f1) = Env x (ConsR y) g (liftC f1)  

  public export
  bind : BiEnv a a' b b' -> Ty a b -> Ty a' b' 
  bind (Env y z f g) (TVar x) = believe_me $ f x   -- TODO: Fix this
  bind (Env y z f g) (TCoVar x) = believe_me $ g x -- TODO: Fix this
  bind env Zero = Zero 
  bind env One = One
  bind env (x ~> y) = bind env x ~> bind env y 
  bind env (x + y) = bind env x + bind env y 
  bind env (Fix s x) = Fix s $ bind (extl env) x 
  bind env (Exists s x) =  Exists s $ bind (extl env) x
  bind env (Bind t f) = bind (kl f env) t
  bind env (NTen tens) = NTen $ map (bind env) tens
  bind env (Variant vars) = Variant $ map (map $ bind env) vars

idSub : (g : Ctx) -> Sub g g d 
idSub [] = absurd
idSub (x :: xs) = \a => TVar a 

public export
IdEnv : {g : Ctx} -> BiEnv g g d d 
IdEnv = Env Id Id TVar TCoVar 

public export
Env1 : Ty g d -> BiEnv (s :: g) g d d 
Env1 t = Env Id Id (\case 
  Here => t
  There n => TVar n) TCoVar
  