module ExpSubst.Polymorphic.CBV.Pipeline.ScopeCheck 

import ExpSubst.Polymorphic.CBV.Raw as Raw 
import ExpSubst.Polymorphic.CBV.Ty 
import ExpSubst.Polymorphic.CBV.Term 
import ExpSubst.Polymorphic.CBV.Pipeline.Parser.Parser
import ExpSubst.Polymorphic.CBV.Pipeline.StructureCtx
import Data.List.Elem 
import Decidable.Equality
import Ctxs.Ctx1 
import Data.Vect 
import Data.Vect.Quantifiers

%hide Data.List1.infixr.(:::)
 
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
checkTy (Variant xs) a b = do 
  --x' <- checkTy x a b 
  
  pure (Variant ?xxx)
checkTy (NTen ns) a b = do 
  ns' <- traverse (\x => checkTy x a b) ns
  pure (NTen (fromList ns'))
checkTy (Fix s x) a b = do 
  x' <- checkTy x (s::a) b 
  pure (Fix s x')
checkTy (Exists s x) a b = do 
  x' <- checkTy x (s::a) b 
  pure (Exists s x')

toScope : Vect n (Ty a b) -> (ns : Vect n String) -> All (Scope (Ty a b)) ns 
toScope [] [] = [] 
toScope (x :: xs) (y :: ys) = InScope x y :: toScope xs ys 

mutual 
  public export
  checkCmd : Raw.Cmd -> (a, b : Ctx) -> (g : Ctx a) -> (d : Ctx b) -> Either String (Cmd g d)
  checkCmd (C x y) a b g d = do 
    x' <- checkTerm x a b g d 
    y' <- checkCoTerm y a b g d
    pure (C x' y') 
  checkCmd (Let (s, ty) v c) a b g d = do 
    ty' <- checkTy ty a b 
    v' <- checkValue v a b g d 
    c' <- checkCmd c a b (s::g) d
    pure (Let c' (env1 v'))
  checkCmd (Let2 (s1, ty1) (s2, ty2) v1 v2 c) a b g d = do 
    ty1' <- checkTy ty1 a b 
    v1' <- checkValue v1 a b g d 
    v2' <- checkValue v2 a b g d 
    c' <- checkCmd c a b (s1::s2::g) d
    pure (Let c' (env2 v1' v2'))
--  checkCmd (LetRec (s, ty) v c) a b g d =  do 
--    ty' <- checkTy ty a b 
--    v' <- checkValue v a b (s::g) d 
--    c' <- checkCmd   c a b (s::g) d
--    pure (LetRec s ty' v' c') 

  checkTerm : Raw.Term -> (a, b : Ctx) -> (g : Ctx a) -> (d : Ctx b) -> Either String (Term g d)
  checkTerm (Val x) a b g d = do 
    x' <- checkValue x a b g d
    pure (Val x')
  checkTerm (Mu (s, ty) c) a b g d = do 
  ty' <- checkTy ty a b 
  c' <- checkCmd c a b g (s::d) 
  pure (Mu s ty' c')

  public export
  checkValue : Raw.Value -> (a, b : Ctx) -> (g : Ctx a) -> (d : Ctx b) -> Either String (Value g d)
  checkValue (Var x) a b g d  = case isElem1 x g of 
    (Just prf) => Right $ Var prf
    Nothing => Left $ "Variable " ++ x ++ " not found in " ++ show g
  checkValue (Pairs ps) a b g d = do 
    x' <- traverse (\p => checkValue p a b g d) ps
    pure (Pairs $ fromList x') 

  checkValue (Inj el v)          a b g d = do 
    x' <- checkValue v a b g d 
    pure (Inj el x')
  checkValue Triv             a b g d = Right Triv
  checkValue (In x)           a b g d = do 
    x' <- checkValue x a b g d 
    pure (In x')
  checkValue (Lam (x, a') (y, b') z) a b g d = do 
    x' <- checkTy a' a b 
    y' <- checkTy b' a b 
    z' <- checkCmd z a b (x :: g) (y :: d)
    pure (Lam x y x' y' z')
  checkValue (Pack ty val) a b g d  = do 
    ty' <- checkTy ty a b 
    val' <- checkValue val a b g d
    pure (Pack ty' val')
--  checkValue (FixV (s, ty) c)     a b g d = do 
--    ty' <- checkTy ty a b 
--    c' <- checkCmd  c a b (s::g) (s::d)
--    pure (FixV s ty' c')
  
  public export
  checkCoTerm : Raw.CoTerm -> (a, b : Ctx) -> (g : Ctx a) -> (d : Ctx b) -> Either String (CoTerm g d)
  checkCoTerm (CoVar x)            a b g d = case isElem1 x d of 
    (Just prf) => Right $ CoVar prf
    Nothing => Left $ "CoVariable " ++ x ++ " not found"
  checkCoTerm Empty                a b g d = Right Empty 
  checkCoTerm (Mut (s, ty) c)      a b g d = do 
    ty' <- checkTy ty a b 
    c' <- checkCmd c a b (s :: g) d 
    pure (Mut s ty' c')
  checkCoTerm (Split scs c) a b g d = 
    let 
      vect = fromList scs
      tys = map snd vect in 
    do 
    tr <- traverse (\t => checkTy t a b) tys
    z' <- checkCmd c a b (addV (map fst vect) g) d
    pure (MatchNPair (toScope tr (map fst vect)) z') 
  checkCoTerm (Case cs) a b g d = do 
    (ls ** vs ** cs') <- toCases cs
    pure (MatchCase cs') where 
      toCases : List (String, (Ty, Cmd)) -> Either String (ls ** vs ** Cases g ls vs d)
      toCases [] = Right ([] ** [] ** None)
      toCases ((n, ty, c) :: xs) = do
        ty' <- checkTy ty a b 
        c' <- checkCmd c a b (n :: g) d 
        (ls ** vs ** cs') <- toCases xs
        pure (n::ls ** n :: vs ** Extend {var=n} n ty' c' cs')

--  checkCoTerm (Case ((x, a', ca) :: (y, b', cb) :: xs)) a b g d = do 
--    x' <- checkTy a' a b 
--    y' <- checkTy b' a b 
--    z' <- checkCmd ca a b (x :: g) d
--    w' <- checkCmd cb a b (y :: g) d
--    pure (Case x y x' y' z' w')
--  checkCoTerm (Case _) a b g d = Left "Only 2-ary sums are implemented atm" 
  checkCoTerm (AppC x y) a b g d = do 
    z' <- checkValue x a b g d
    w' <- checkCoTerm y a b g d
    pure (AppC z' w')
  checkCoTerm (Out (sf, ty) k z) a b g d = do 
    ty' <- checkTy ty (k::a) b 
    z' <- checkCmd z a b (sf :: g) d
    pure (Out sf ty' z')
  checkCoTerm (Unpack (sf, ty) k cmd) a b g d = do 
    ty' <- checkTy ty (k::a) b 
    cmd' <- checkCmd cmd (k::a) b (sf :: (k ::: g)) d
    pure (Unpack sf k ty' cmd')

public export
checkCmdStruct : (s : StructSig) -> Either String (Cmd s.ctxg s.ctxd)
checkCmdStruct (Str ctxa ctxb ctxg ctxd cmd) = checkCmd cmd ctxa ctxb ctxg ctxd
