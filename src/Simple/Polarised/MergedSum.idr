module Simple.Polarised.MergedSum

import Ctxs.Run 
import Simple.Polarised.Ty 

-- Version of Term that merges the judgements as much as possible
mutual 
  public export
  data Cmd : (k : Kind) -> Ctx -> Ctx -> Type where 
    C   : {a : Ty k} -> Term k g a d -> Match k g a d -> Cmd k g d

  public export
  data Term : (k : Kind) -> Ctx -> Ty k -> Ctx -> Type where
    Val  : Value k g a d -> Term k g a d
    MuP  : Cmd Set g (a::d) -> Term Set g a d
    MuN  : Cmd Op (a::g) d  -> Term Op g a d

  public export
  data Value : (k : Kind) -> Ctx -> Ty k -> Ctx -> Type where    
    VarP  : Elem Set a g -> Value Set g a d
    VarKP : Elem (Set * Set) a g -> Value (Set * Set) g a d
    VarFuncP : Elem (Set ~> Set) a g -> Value (Set ~> Set) g a d

    VarN  : Elem Op  a d -> Value Op  g a d
    Pair  : {a, b : Ty k} -> Value k g a d -> Value k g b d -> Value k g (Mult a b) d
    Inl   : {x, y : Ty k} -> Value k g x d -> Value k g (Add x y) d
    Inr   : {x, y : Ty k} -> Value k g y d -> Value k g (Add x y) d
    Init  : Value k g One d

    NotNR : {e : Ty Op}  -> Value Op g e d -> Value Set g (NotN e) d
    DownR : {e : Ty Op}  -> Match Op g e d -> Value Set g (Down e) d 
    NotPL : {e : Ty Set} -> Value Set g e d -> Value Op g (NotP e) d
    UpL   : {e : Ty Set} -> Match Set g e d -> Value Op g (Up e) d

  public export
  data Match : (k : Kind) -> Ctx -> Ty k -> Ctx -> Type where
    CoVarP  : Elem Set a d -> Match Set g a d
    CoVarKP : Elem (Set * Set) a d -> Match (Set * Set) g a d

    CoVarN  : Elem Op  a g -> Match Op  g a d

    EmptyP : Match Set g a d
    EmptyN : Match Op g a d 

    MutP   : Cmd Set (a::g) d -> Match Set g a d
    MutN    : {a : Ty Op}     -> Cmd Op g (a::d) -> Match Op g a d

    MatchSum  : {x, y : Ty Set} -> Cmd Set (x::g) d -> Cmd Set (y::g) d -> Match Set g (Sum x y) d 
    MatchWith : {a, b : Ty Op}  -> Cmd Op g (a::d)  -> Cmd Op g (b::d)  -> Match Op g (With a b) d

    MatchPair : {x, y : Ty Set} -> Cmd Set (x::y::g) d -> Match Set g (Ten x y) d
    MatchPara : {a, b : Ty Op}  -> Cmd Op g (a::b::d) -> Match Op g (Par a b) d

    MatNegL : {a : Ty Op} -> Cmd Op g (a::d) -> Match Set g (NotN a) d 
    MatNegR : {a : Ty Set} -> Cmd Set (a::g) d -> Match Op g (NotP a) d 

    MatDown : {a : Ty Op} -> Cmd Op (a::g) d -> Match Set g (Down a) d
    MatUp : {a : Ty Set} -> Cmd Set g (a::d) -> Match Op g (Up a) d
 

-- Positive identity 
posId : {a : Ty Set} -> Cmd Set [a] [a]
posId = C (Val $ VarP Here) (CoVarP Here)

-- Negative identity
negId : {a : Ty Op} -> Cmd Op [a] [a]
negId = C (Val $ VarN Here) (CoVarN Here)

prodId : {a : Ty (Set * Set)} -> Cmd (Set * Set) [a] [a]
prodId = C (Val $ VarKP Here) (CoVarKP Here)

-- Full identity 
id : {a : Ty k} -> Cmd k [a] [a]
id = C (Val $ ?varp Here) (?covar Here)

-- Injection into a strict sum
posInL : {a, b : Ty Set} -> Cmd Set [a] [Sum a b]
posInL = C (Val $ Inl $ VarP Here) (CoVarP Here)

-- Projection from a lazy product
negFst :  {a, b : Ty Op} -> Cmd Op [With a b] [a]
negFst = C (Val $ Inl $ VarN Here) (CoVarN Here) 

-- Intro for positive pair
posPair : {a, b : Ty Set} -> Cmd Set [a, b] [Ten a b]
posPair = C (Val $ Pair (VarP Here) (VarP $ There Here)) (CoVarP Here)

-- Elimination for a negative sum
negPar : {a, b : Ty Op} -> Cmd Op [Par a b] [a, b]  
negPar = C (Val $ Pair (VarN Here) (VarN $ There Here)) (CoVarN Here) 

-- | Derived 
--    Fst    : {a : Ty Op} -> Stack g a d                -> Stack g (With a b) d 
--    Snd    : {b : Ty Op} -> Stack g b d                -> Stack g (With a b) d 
--    Para   : {a, b : Ty Op} -> Stack g a d -> Stack g b d -> Stack g (Par a b) d

data Env : Ctx -> Ctx -> Ctx -> Type where 
  NilV  : Env g [] d 
  ConsV : Env g g' d -> Value Set g a d -> Env g (a::g') d 
  ConsT : Env g g' d -> Match Op g a d -> Env g (a::g') d 

public export
data CoEnv : Ctx -> Ctx -> Ctx -> Type where 
  NilS  : CoEnv g d []
  ConsS : CoEnv g d d' -> Value Op g a d -> CoEnv g d (a :: d') 
  ConsC : CoEnv g d d' -> Match Set g a d -> CoEnv g d (a :: d') 

subst1P : {g, d : Ctx} -> {a : Ty Set} -> Cmd Set (a :: g) d -> Value Set g a d -> Cmd Set g d
--subst1P c v = ?subst (ConsV idSub v) idCoSub c

cosubst1N : {g, d : Ctx} -> {a : Ty Op} -> Cmd Op (a :: g) d -> Match Op g a d -> Cmd Op g d
--cosubst1N c t = subst (ConsT idSub t) idCoSub c

cosubst1P : {g, d : Ctx} -> {a : Ty Set} -> Cmd Set g (a :: d) -> Match Set g a d -> Cmd Set g d
--cosubst1P c co = subst idSub (ConsC idCoSub co) c

subst1N   : {g, d : Ctx} -> {a : Ty Op} -> Cmd Op g (a :: d) -> Value Op g a d -> Cmd Op g d
--subst1N body s = subst idSub (ConsS idCoSub s) body  

subst2P : {g, d : Ctx} -> {a, b : Ty Set} 
       -> Cmd Set (a :: (b :: g)) d -> Value Set g a d -> Value Set g b d -> Cmd Set g d
--subst2P c v1 v2 = subst (ConsV (ConsV idSub v2) v1) idCoSub c 

subst2N :  {g, d : Ctx} -> {a, b : Ty Op} 
       -> Cmd Op g (a :: b :: d) -> Value Op g a d -> Value Op g b d -> Cmd Op g d
--subst2N body s1 s2 = subst idSub (ConsS (ConsS idCoSub s2) s1) body 

reduce : {g, d : Ctx} -> Cmd k g d -> Run (Cmd k g d)
reduce (C (MuP c) e)                    = Ok $ cosubst1P c e
reduce (C (Val v) (MutP c))             = Ok $ subst1P c v
reduce (C (Val (Pair t u)) (MatchPair c))   = Ok $ subst2P c t u
reduce (C (Val (Inl v)) (MatchSum l _))     = Ok $ subst1P l v 
reduce (C (Val (Inr v)) (MatchSum _ r))     = Ok $ subst1P r v
reduce (C (Val (NotNR s)) (MatNegL c))  = Ok $ ?xx $ subst1N c s
reduce (C (Val (DownR t)) (MatDown c))  = Ok $ ?ooo --cosubst1N c t
reduce (C (MuN c) t)                 = Ok $ cosubst1N c t 
reduce (C (Val s) (MutN c))          = Ok $ subst1N c s
reduce (C (Val (Inl s)) (MatchWith l _)) = Ok $ subst1N l s
reduce (C (Val (Inr s)) (MatchWith _ r)) = Ok $ subst1N r s
reduce (C (Val (Pair l r)) (MatchPara c)) = Ok $ subst2N c l r
reduce (C (Val (NotPL s)) (MatNegR c)) = ?hmm --Ok $ subst1P c s
reduce (C (Val (UpL s)) (MatUp c))  = ?oof --Ok $ cosubst1P c s
reduce _ = Stop 