import Data.List.Elem

-- Using codebruijn encoding for the syntax
data Ty = Imp Ty Ty | Prod Ty Ty
        | Sub Ty Ty | Sum  Ty Ty

data Cover : (k, l, m : List a) -> Type where
  Done   :                Cover      []       []       []
  Left   : Cover k l m -> Cover (a :: k)       l  (a :: m)
  Right  : Cover k l m -> Cover       k  (a :: l) (a :: m)
  Both   : Cover k l m -> Cover (a :: k) (a :: l) (a :: m)

idL : {g : List Ty} -> Cover g [] g
idL {g = []} = Done 
idL {g = (x :: xs)} = Left $ idL {g = xs} 

idR : {g : List Ty} -> Cover [] g g
idR {g = []} = Done 
idR {g = (x :: xs)} = Right $ idR {g = xs} 

mutual
  data Cmd : List Ty -> List Ty -> Type where
    C : Cover k l m -> Cover g h i  
      -> Term k a g -> CoTerm l a h -> Cmd m i

  data Term : List Ty -> Ty -> List Ty -> Type where
    Var  : Term [a] a d
    Mu   : Cmd g (a::d) -> Term g a d
    Lam  : Term (a::g) b d -> Term g (Imp a b) d
    CApp : Cover k l m -> Cover g h i 
        -> Term k a g -> CoTerm l b h -> Term m (Sub a b) i
    Pair : Cover k l m -> Cover g h i 
        -> Term k a g -> Term l b h -> Term m (Prod a b) i
    Inl  : Term g a d -> Term g (Sum a b) d
    Inr  : Term g b d -> Term g (Sum a b) d

  data CoTerm : List Ty -> Ty -> List Ty -> Type where
    CoVar : CoTerm g a [a]
    Mut   : Cmd (a::g) d -> CoTerm g a d
    AppC  : Cover k l m -> Cover g h i 
        -> Term k a g -> CoTerm l b h -> CoTerm m (Imp a b) i
    SLam  : CoTerm g a (b::d) -> CoTerm g (Sub a b) d
    MatP  : Cmd (a::b::g) d -> CoTerm g (Prod a b) d
    MatS  : Cover k l m -> Cover g h i 
        -> Cmd (a::k) g -> Cmd (b::l) h -> CoTerm m (Sum a b) i

fst : {g, d : List Ty} -> Term g (Prod a b) d -> Term g a d
fst t =  
  Mu $ 
    C idL (Right idL) t (MatP $ C (Both $ Right Done) (Right Done) Var CoVar)

snd : {g, d : List Ty} -> Term g (Prod a b) d -> Term g b d
snd t =  
  Mu $ 
    C idL (Right idL) t (MatP $ C (Right $ Left Done) (Right Done) Var CoVar)

outl : {g, d : List Ty} -> CoTerm g (Sum a b) d -> CoTerm g a d
outl e = Mut $ C (Left idR) idR (Inl $ Var) e

outr : {g, d : List Ty} -> CoTerm g (Sum a b) d -> CoTerm g b d
outr e = Mut $ C (Left idR) idR (Inr $ Var) e

curry : {g, d : List Ty} -> Term g (Imp (Prod a b) c) d -> Term g (Imp a (Imp b c)) d
curry t 
  = Lam $ Lam $ Mu $ 
    C (Right $ Right idL) (Right idL) 
      t 
      (AppC (Both $ Both Done) (Right Done) 
        (Pair (Right $ Left Done) Done Var Var) 
        CoVar)

uncurry : {g, d : List Ty} -> {a, b : Ty} -> Term g (Imp a (Imp b c)) d -> Term g (Imp (Prod a b) c) d
uncurry t = Lam $ Mu $ C (Right idL) (Right idL) 
  t (AppC (Both idR) (Right Done) (fst $ Var) (AppC (Left idR) (Right idL) (snd $ Var) CoVar))


{-
subHd : Term g (Sub a b) d -> Term g a d
subHd t = Mu $ C (shiftTerm t) (SLam $ CoVar $ There Here)

subTl : Term g b d -> CoTerm g (Sub a b) d
subTl t = SLam $ Mut $ C (shiftTerm t) (CoVar Here)

cocurry : Term g (Imp a (Sum b c)) d -> Term g (Imp (Sub a b) c) d
cocurry t = Lam $ Mu $ C (shiftTerm t)
                         (AppC (subHd $ Var Here)
                               (MatS (C (Var $ There Here)
                                        (subTl $ Var Here))
                                     (C (Var Here) (CoVar Here))))

councurry : Term g (Imp (Sub a b) c) d -> Term g (Imp a (Sum b c)) d
councurry t = Lam $ Mu $ C (shiftTerm t)
                           (AppC (CApp (Var Here) (outl $ CoVar Here)) (outr $ CoVar Here))
-}