module Simple.CBV.TypeCheck.DerivationMap

import Simple.CBV.Ty 
import Simple.CBV.ScopeCheck.Scoped
import Ctxs.RelevantVect

import Data.List.Elem
import Data.Vect 
import Decidable.Equality 
import Simple.CBV.Parse.Raw


-- A partial key-value store
data Map : (a, b : Type) -> List a -> List (Maybe b) -> Type where 
  Nil : Map a b [] [] 
  Cons : (s : a) -> (el : Maybe b) -> Map a b as bs -> Map a b (s::as) (el::bs) 

-- A derivation context is a partial mapping from strings to types
Ctx : List Name -> List (Maybe Ty) -> Type 
Ctx = Map String Ty  

data Elem2 : a -> b -> Map a b ns bs -> Type where
  Here2 : Elem2 x y (Cons x (Just y) ms)
  There2 : Elem2 x y ms -> Elem2 x y (Cons z w ms)

data UnionList : List (Maybe a) -> List (Maybe a) -> List (Maybe a) -> Type where 
  Done' : UnionList [] [] [] 
  Left' : UnionList l1 l2 l3 -> UnionList (a::l1) (Nothing::l2) (a::l3)
  Right' : UnionList l1 l2 l3 -> UnionList (Nothing::l1) (a::l2) (a::l3)
  Neither' : UnionList l1 l2 l3 -> UnionList (Nothing::l1) (Nothing::l2) (Nothing::l3)
  Both' : UnionList l1 l2 l3 -> UnionList (a::l1) (a::l2) (a::l3)

-- tys3 = join tys tys'
data Union : (ns : List a) -> Map a b ns tys -> Map a b ns tys' -> Map a b ns tys'' -> Type where 
  Done    : Union [] [] [] []
  Left    : Union ns m1 m2 m3 -> Union (s::ns) (Cons s a m1) (Cons s Nothing m2) (Cons s a m3)
  Right   : Union ns m1 m2 m3 -> Union (s::ns) (Cons s Nothing m1) (Cons s a m2) (Cons s a m3)
  Neither : Union ns m1 m2 m3 -> Union (s::ns) (Cons s Nothing m1) (Cons s Nothing m2) (Cons s Nothing m3)

  Both    : Union ns m1 m2 m3 -> Union (s::ns) (Cons s a m1) (Cons s a m2) (Cons s a m3)
  -- merge neither and both? 

decUnion : (DecEq b) => (xs : Map a b as bs) -> (ys : Map a b as bs') 
        -> Maybe (bs'' : List (Maybe b) ** (zs : Map a b as bs'' ** Union as xs ys zs))
decUnion [] [] = Just ([] ** [] ** Done)
decUnion (Cons s Nothing x) (Cons s b w) = do 
  (bs'' ** (zs ** u)) <- decUnion x w 
  pure (b :: bs'' ** Cons s b zs ** Right u)
decUnion (Cons s (Just y) x) (Cons s Nothing w) = do 
  (bs'' ** (zs ** u)) <- decUnion x w 
  pure (Just y :: bs'' ** Cons s (Just y) zs ** Left u)
decUnion (Cons s (Just y) x) (Cons s (Just z) w) with (decEq y z)
  decUnion (Cons s (Just y) x) (Cons s (Just y) w) | (Yes Refl) = do 
    (bs'' ** (zs ** u)) <- decUnion x w 
    pure (Just y :: bs'' ** Cons s (Just y) zs ** Both u)
  decUnion (Cons s (Just y) x) (Cons s (Just z) w) | (No contra) = Nothing  

newMap : {as : List a} -> (bs : List (Maybe b) ** Map a b as bs)
newMap {as = []} = ([] ** Nil) 
newMap {as = (x :: xs)}  = let (as' ** m') = newMap {as=xs} in 
  (Nothing::as' ** Cons x Nothing m')

singleton : {as : List a} -> (s : a) -> b -> Elem s as -> (bs : List (Maybe b) ** Map a b as bs) 
singleton {as = []} s b el = ([] ** Nil)
singleton {as = (x :: xs)} x b Here = let 
  (bs ** m') = newMap {as=xs} in 
    (Just b::bs ** Cons x (Just b) m') 
singleton {as = (x :: xs)} s b (There y) = let 
  (as' ** m') = singleton {as=xs} s b y in 
    (Nothing :: as' ** Cons x Nothing m')

find : {0 el : a} -> Map a b as bs -> Elem el as -> (b ** Elem b bs)
find [] Here impossible
find [] (There x) impossible
find (Cons s x z) Here = (x ** Here)
find (Cons s x z) (There y) = let (b ** prf) = find z y in (b ** There prf)

-- interesting - need to express that bs changes 
--set : DecEq a => {as : List a} -> (s : a) -> Elem s as -> b 
--  -> Map a b as bs -> Maybe (Map a b as bs)  
--set s Here b (Cons s Nothing y) = Just $ Cons s (Just b) y
--set s Here b (Cons s (Just x) y) = ?what_12 
--set s (There x) b (Cons y el z) = ?what_10 

mutual
  public export
  data DerivCmd : (g : Ctx gs gtys) -> (d : Ctx ds dtys) -> Cmd gs ds -> Type where 
    C :  {g1 : Ctx gs gtys} -> {g2 : Ctx gs gtys'} -> {g : Ctx gs gtys''} 
      -> {d1 : Ctx ds dtys} -> {d2 : Ctx ds dtys'} -> {d : Ctx ds dtys''} 
      -> Union gs g1 g2 g -> Union ds d1 d2 d 
      -> DerivTerm g1 d1 term ty -> DerivCoTerm g2 d2 coterm ty 
      -> DerivCmd g d (C term coterm)  

  public export
  data DerivTerm : (g : Ctx gs gtys) -> (d : Ctx ds dtys) -> Term gs ds -> Ty -> Type where
    Val  : DerivValue g1 d1 val ty ->  DerivTerm g1 d1 (Val val) ty
    Mu   : DerivCmd g (Cons a (Just ta) d) cmd -> DerivTerm g d (Mu a cmd) ta

  public export
  data DerivValue : (g : Ctx gs gtys) -> (d : Ctx ds dtys) -> Value gs ds -> Ty -> Type where
    Pair : {g1 : Ctx gs gtys} -> {g2 : Ctx gs gtys'} -> {g : Ctx gs gtys''} 
       -> {d1 : Ctx ds dtys} -> {d2 : Ctx ds dtys'} -> {d : Ctx ds dtys''} 
       -> Union gs g1 g2 g -> Union ds d1 d2 d 
       -> DerivValue g1 d1 v1 ty1 -> DerivValue g2 d2 v2 ty2 
       -> DerivValue g d (Pair v1 v2) (Ten ty1 ty2)
    Var : {g : Ctx gs gtys} -> (e : Elem s gs) -> (prf : Elem (Just ty) gtys) -> DerivValue g d (Var s e) ty 

  public export
  data DerivCoTerm : (g : Ctx gs gtys) -> (d : Ctx ds dtys) -> CoTerm gs ds -> Ty -> Type where
    CoVar : {d : Ctx ds dtys} -> (prf : Elem (Just ty) dtys) -> (e : Elem s ds) -> DerivCoTerm g d (CoVar s e) ty
    MatP : DerivCmd (Cons vx (Just xty) (Cons vy (Just yty) g)) d cmd -> DerivCoTerm g d (MatP vx vy cmd) (Ten xty yty)
    MatS : {g : Ctx gs gtys''} -> {d : Ctx ds dtys''} -> Union gs g1 g2 g -> Union ds d1 d2 d 
        -> DerivCmd (Cons vx (Just xty) g1) d1 cmd1 -> DerivCmd (Cons vy (Just yty) g2) d2 cmd2 
        -> DerivCoTerm g d (MatS vx vy cmd1 cmd2) (Sum xty yty)

data CheckT : (gs, ds : Names) -> Term gs ds -> Ty -> Type where
  OkT  : (g : Ctx gs gtys) -> (d : Ctx ds dtys) -> (t : Term gs ds) -> DerivTerm g d t ty -> CheckT gs ds t ty
  BadT : {t : Term g d} -> CheckT g d t ty

data CheckV : (gs, ds : Names) -> Value gs ds -> Ty -> Type where
  OkV  : (g : Ctx gs gtys) -> (d : Ctx ds dtys) -> (v : Value gs ds) -> DerivValue g d v ty -> CheckV gs ds v ty
  BadV : {t : Value g d} -> CheckV g d t ty

public export
data CheckCmd : (gs, ds : Names) -> Cmd gs ds -> Type where
  YesCmd : (g : Ctx gs gtys) -> (d : Ctx ds dtys) -> (c : Cmd gs ds) -> DerivCmd g d c -> CheckCmd gs ds c 
  NoCmd : {c : Cmd g d} -> CheckCmd g d c

public export
data SynthC :  (gs, ds : Names) -> CoTerm gs ds -> Type where 
  YesC : (g : Ctx gs gtys) -> (d : Ctx ds dtys) -> (c : CoTerm gs ds) 
      -> (ty ** DerivCoTerm g d c ty) -> SynthC gs ds c 
  NoC : {c : CoTerm g d} -> SynthC g d c 

mutual
  checkCmd : (gs : Names) -> (d : Ctx ds dtys) -> (c : Cmd gs ds) -> CheckCmd gs ds c 
  checkCmd g d (C t m) with (synthCoTerm g d m)
    checkCmd g d (C t m) | (YesC gm dm m (ty ** dco)) with (checkTerm g d ty t)
      checkCmd g d (C t m) | (YesC gm dm m (ty ** dco)) | (OkT gm' dm' t dtrm) with (decUnion gm' gm, decUnion dm' dm)
        checkCmd g d (C t m) | (YesC gm dm m (ty ** dco)) | (OkT gm' dm' t dtrm) | ((Just ((fst ** gm'' ** unig))), Just ((fst' ** dm'' ** unid))) 
          = YesCmd gm'' dm'' (C t m) (C unig unid dtrm dco)
        checkCmd g d (C t m) | (YesC gm dm m (ty ** dco)) | (OkT gm' dm' t dtrm) | (_, _) = NoCmd
      checkCmd g d (C t m) | (YesC gm dm m (ty ** dco)) | BadT = NoCmd   
    checkCmd g d (C t m) | NoC = NoCmd  

  checkTerm : (gs : Names) -> (d : Ctx ds dtys) -> (ty : Ty) -> (t : Term gs ds) -> CheckT gs ds t ty 
  checkTerm gs d ty (Val v) with (checkValue gs d ty v)
    checkTerm g d ty (Val v) | (OkV x y v dv) 
    = OkT x y (Val v) (Val dv) 
    checkTerm g d ty (Val v) | BadV = BadT  
  checkTerm g d ty (Mu s x) = ?who_1 

  checkValue : (gs : Names) -> (d : Ctx ds dtys) -> (ty : Ty) -> (v : Value gs ds) -> CheckV gs ds v ty 
  checkValue g d ty (Var s prf) = case (singleton {as=g} s ty prf) of 
    ((fst ** ctxg)) => OkV ctxg d (Var s prf) (Var prf (believe_me prf)) -- TODO: This is a hack!!  
  checkValue g d ty (Pair x y) = ?what_1 
  checkValue g d ty (Lam a b x) = ?what_2 
  checkValue g d ty (Inl x) = ?what_3 
  checkValue g d ty (Inr x) = ?what_4 
  checkValue g d ty (FixV a x) = ?what_5 
  checkValue g d One Triv = ?what_6 
  checkValue g d ty Triv = BadV

  synthCoTerm : (gs : Names) -> (d : Ctx ds dtys) -> (c : CoTerm gs ds) -> SynthC gs ds c 
  synthCoTerm g d (CoVar s prf) = case find d prf of 
    ((Nothing ** snd)) => NoC 
    ((Just x) ** snd) => YesC (newMap.snd) d (CoVar s prf) (x ** CoVar snd prf)
  synthCoTerm g d Empty = ?when_1 
  synthCoTerm g d (Mut s x) = ?when_2 
  synthCoTerm g d (MatP l r cmd) with (checkCmd (l::r::g) d cmd)
    synthCoTerm g d (MatP l r cmd') | (YesCmd (Cons l (Just lty) (Cons r (Just rty) g')) d' cmd' dcmd) 
      = YesC g' d' (MatP l r cmd') (Ten lty rty ** MatP dcmd)
    synthCoTerm g d (MatP l r cmd') | (YesCmd (Cons l lty (Cons r rty g')) d' cmd' dcmd) 
      = ?oooops -- this needs to have fromMaybe to allow for the Top type
    synthCoTerm g d (MatP l r x) | NoCmd = NoC 
  synthCoTerm g d (MatS l r cl cr) with (checkCmd (l::g) d cl, checkCmd (r::g) d cr) 
    synthCoTerm g d (MatS l r x y) | ((YesCmd (Cons l tyl gm) dm x v), (YesCmd (Cons r tyr gm') dm' y v')) with (decUnion gm gm', decUnion dm dm')
          synthCoTerm g d (MatS l r x y) | ((YesCmd (Cons l (Just tyl) gm) dm x dc1), (YesCmd (Cons r (Just tyr) gm') dm' y dc2)) | ((Just ((fst ** gm'' ** unig))), Just ((fst' ** dm'' ** unid))) 
            = YesC gm'' dm'' (MatS l r x y) (Sum tyl tyr ** MatS unig unid dc1 dc2)
          synthCoTerm g d (MatS l r x y) | ((YesCmd (Cons l tyl gm) dm x v), (YesCmd (Cons r tyr gm') dm' y v')) | (_, _) = ?what_0
    synthCoTerm g d (MatS l r x y) | (_, _) = NoC  
  synthCoTerm g d (AppC x y) = ?when_5 


run : Cmd -> {ds : Names} -> (gs : Names) -> (d : Ctx ds dtys) -> Maybe (c : Cmd gs ds ** CheckCmd gs ds c)
run cmd gs d = case Scoped.checkCmd cmd gs ds of 
  Nothing => Nothing
  (Just c') => let x = DerivationMap.checkCmd gs d c' in 
    Just $ (c' ** x)  


runex = run chkMerge ["sum a b"] (Cons "c" (Just NAT) Nil)