module Simple.Polarised.Unity
import Simple.Polarised.Ty

data Ctx : Type where
  Nil : Ctx
  (::) : {k : Kind} -> Ty k -> Ctx -> Ctx

public export
(++) : Ctx -> Ctx -> Ctx
(++) [] as = as
(++) (x::xs) as = x :: (xs ++ as)

public export
data Elem : (k : Kind) -> Ty k -> Ctx -> Type where
  Here  : Elem k x (x :: xs)
  There : Elem k x ys -> Elem k x (y::ys)

mutual
  public export
  -- +ve and -ve Commands are indexed by a kind
  data Cmd : Ctx -> Kind -> Ctx -> Type where
    CPos : {a : Ty Set} -> TermP g a d   -> CoTermP g a d -> Cmd g Set d
    CNeg : {a : Ty Op}  -> CoTermN g a d -> TermN g a d -> Cmd g Op d

  -- +ve terms
  public export
  data TermP : Ctx -> Ty Set -> Ctx -> Type where
    MuP : Cmd g Set (a::d) -> TermP g a d
    Val : Value g a d -> TermP g a d

  -- -ve coterms
  public export
  data CoTermN : Ctx -> Ty Op -> Ctx -> Type where
    MutN   : Cmd (a::g) Op d              -> CoTermN g a d
    CoVal  : Stack g a d                  -> CoTermN g a d

  -- +ve Values
  public export
  data Value : Ctx -> Ty Set -> Ctx -> Type where
    VarP  : Elem Set a g -> Value g a d
    Pair  : {a, b : Ty Set} -> Value g a d -> Value g b d -> Value g (Ten a b) d
    Inl   : {x, y : Ty Set} -> Value g x d -> Value g (Sum x y) d
    Inr   : {x, y : Ty Set} -> Value g y d -> Value g (Sum x y) d
    Init  : Value g One d
    NotNR : {e : Ty Op} -> Stack g e d -> Value g (NotN e) d
    DownR : {e : Ty Op} -> TermN g e d -> Value g (Down e) d

  -- -ve Values
  public export
  data Stack : Ctx -> Ty Op -> Ctx -> Type where
    VarN   : Elem Op a d -> Stack g a d
    Empty  : Stack g a d
    Fst    : {a : Ty Op} -> Stack g a d -> Stack g (With a b) d
    Snd    : {b : Ty Op} -> Stack g b d -> Stack g (With a b) d
    Para   : {a, b : Ty Op} -> Stack g a d -> Stack g b d -> Stack g (Par a b) d
    True  : Stack g One d
    NotPL : {e : Ty Set} -> Value g e d -> Stack g (NotP e) d
    UpL   : {e : Ty Set} -> CoTermP g e d -> Stack g (Up e) d

  -- +ve coterms
  public export
  data CoTermP : Ctx -> Ty Set -> Ctx -> Type where
    CoVarP : Elem Set a d -> CoTermP g a d
    EmptyP : CoTermP g a d
    MutP : Cmd (a::g) Set d -> CoTermP g a d
    MatchPair : {x, y : Ty Set} -> Cmd (x::y::g) Set d -> CoTermP g (Ten x y) d
    Case : {x, y : Ty Set} -> Cmd (x::g) Set d -> Cmd (y::g) Set d -> CoTermP g (Sum x y) d
    MatchNegL : {a : Ty Op} -> Cmd g Set (a::d) -> CoTermP g (NotN a) d
    MatchDown : {a : Ty Op} -> Cmd (a::g) Set d -> CoTermP g (Down a) d

  -- -ve terms
  data TermN : Ctx -> Ty Op -> Ctx -> Type where
    CoVarN : {a : Ty Op} -> Elem Op a g -> TermN g a d
    MuN : {a : Ty Op} -> Cmd g Op (a::d) -> TermN g a d
    CoCase : {a, b : Ty Op} -> Cmd g Op (a::d)
           -> Cmd g Op (b::d) -> TermN g (With a b) d
    CoMatchPar : {a, b : Ty Op} -> Cmd g Op (a::b::d) -> TermN g (Par a b) d
    CoMatchNegR : {a : Ty Set} -> Cmd (a::g) Op d -> TermN g (NotP a) d
    CoMatchUp : {a : Ty Set}   -> Cmd g Op (a::d) -> TermN g (Up a) d
