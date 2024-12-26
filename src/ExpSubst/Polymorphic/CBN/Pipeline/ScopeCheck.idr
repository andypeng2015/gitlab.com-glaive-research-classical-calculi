module ExpSubst.Polymorphic.CBN.Pipeline.ScopeCheck 

import ExpSubst.Polymorphic.CBN.Raw as Raw 
import ExpSubst.Polymorphic.CBN.Ty 
import ExpSubst.Polymorphic.CBN.Term 
import Data.List.Elem 
import Decidable.Equality
import Ctxs.Ctx1 

public export
checkTy : Raw.Ty -> (a, b : Ctx) -> Either String (Ty a b)
checkTy (TVar str) a b = case isElem str a of 
  (Yes prf) => Right $ TVar prf 
  (No contra) => Left $ "Type Variable " ++ str ++ " not found"
checkTy (TCoVar str) a b = case isElem str b of 
  (Yes prf) => Right $ TCoVar prf 
  (No contra) => Left $ "Type CoVariable " ++ str ++ " not found"
checkTy Zero a b = Right Zero
checkTy One a b = Right One
checkTy (x ~> y) a b = do 
  x' <- checkTy x a b 
  y' <- checkTy y a b 
  pure (x' ~> y')
checkTy (x && y) a b = do 
  x' <- checkTy x a b 
  y' <- checkTy y a b 
  pure (x' && y')
checkTy (x `Par` y) a b = do 
  x' <- checkTy x a b 
  y' <- checkTy y a b 
  pure (x' `Par` y')
checkTy (Nu s x) a b = do 
  x' <- checkTy x a (s::b) 
  pure (Nu s x')
checkTy (Forall s x) a b = do 
  x' <- checkTy x a (s::b) 
  pure (Forall s x')

mutual 
  public export
  checkCmd : Raw.Cmd -> (a, b : Ctx) -> (g : Ctx a) -> (d : Ctx b) -> Either String (Cmd g d)
  checkCmd (C x y) a b g d = do 
    x' <- checkTerm x a b g d 
    y' <- checkCoTerm y a b g d
    pure (C x' y') 
  checkCmd (Let (s, ty) v c) a b g d = do 
    ty' <- checkTy ty a b 
    v' <- checkStack v a b g d 
    c' <- checkCmd c a b g (s::d)
    pure (Let c' (env1 v'))
  checkCmd (Let2 (s1, ty1) (s2, ty2) v1 v2 c) a b g d = do 
    ty1' <- checkTy ty1 a b 
    v1' <- checkStack v1 a b g d 
    v2' <- checkStack v2 a b g d 
    c' <- checkCmd c a b g (s1::s2::d)
    pure (Let c' (env2 v1' v2'))

  checkCoTerm : Raw.CoTerm -> (a, b : Ctx) -> (g : Ctx a) -> (d : Ctx b) -> Either String (CoTerm g d)
  checkCoTerm (Stk x) a b g d = do 
    x' <- checkStack x a b g d
    pure (Stk x')
  checkCoTerm (Mu (s, ty) c) a b g d = do 
  ty' <- checkTy ty a b 
  c' <- checkCmd c a b (s::g) d 
  pure (MuN s ty' c')

  public export
  checkStack : Raw.Stack -> (a, b : Ctx) -> (g : Ctx a) -> (d : Ctx b) -> Either String (Stack g d)
  checkStack (CoVar x) a b g d  = case isElem1 x d of 
    (Just prf) => Right $ CoVar prf
    Nothing => Left $ "Variable " ++ x ++ " not found"
  checkStack (Para x y) a b g d = do 
    x' <- checkStack x a b g d  
    y' <- checkStack y a b g d 
    pure (Para x' y') 
  checkStack (Fst x)          a b g d = do 
    x' <- checkStack x a b g d 
    pure (Fst x')
  checkStack (Snd x)          a b g d = do 
    x' <- checkStack x a b g d 
    pure (Snd x')
  checkStack Empty             a b g d = Right Empty
  checkStack (Out x)           a b g d = do 
    x' <- checkStack x a b g d 
    pure (Out x')
  checkStack (AppC x y) a b g d = do 
    z' <- checkTerm x a b g d
    w' <- checkStack y a b g d
    pure (AppC z' w')
  checkStack (TLam ty val) a b g d  = do 
    ty' <- checkTy ty a b 
    val' <- checkStack val a b g d
    pure (TLam ty' val')
  
  public export
  checkTerm : Raw.Term -> (a, b : Ctx) -> (g : Ctx a) -> (d : Ctx b) -> Either String (Term g d)
  checkTerm (Var x)            a b g d = case isElem1 x g of 
    (Just prf) => Right $ Var prf
    Nothing => Left $ "Variable " ++ x ++ " not found"
  checkTerm (Mut (s, ty) c)      a b g d = do 
    ty' <- checkTy ty a b 
    c' <- checkCmd c a b g (s :: d) 
    pure (MutN s ty' c')
  checkTerm (MatPar (x, a') (y, b') z) a b g d = do 
    x' <- checkTy a' a b 
    y' <- checkTy b' a b 
    z' <- checkCmd z a b g (x :: y :: d)
    pure (MatPar x y x' y' z')
  checkTerm (MatR (x, a') (y, b') z w) a b g d = do 
    x' <- checkTy a' a b 
    y' <- checkTy b' a b 
    z' <- checkCmd z a b g (x :: d)
    w' <- checkCmd w a b g (y :: d)
    pure (MatR x y x' y' z' w')
  checkTerm (Lam (x, a') (y, b') z) a b g d = do 
    x' <- checkTy a' a b 
    y' <- checkTy b' a b 
    z' <- checkCmd z a b (x :: g) (y :: d)
    pure (LamN x y x' y' z')
  checkTerm (In (sf, ty) k z) a b g d = do 
    ty' <- checkTy ty a (k::b) 
    z' <- checkCmd z a b g (sf :: d)
    pure (In sf ty' z')
  checkTerm (RTLam (sf, ty) k cmd) a b g d = do 
    ty' <- checkTy ty a (k::b) 
    cmd' <- checkCmd cmd a (k::b) g (sf :: k ::: d)
    pure (RTLam sf k ty' cmd')
