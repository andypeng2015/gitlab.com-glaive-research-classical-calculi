import Data.List.Elem

Ctx : Type
Ctx = List String

mutual
  data Cmd : Ctx -> Ctx -> Type where
    C : Term n m -> CoTerm n m -> Cmd n m

  data Term : Ctx -> Ctx -> Type where
    Var : Elem s n -> Term n m
    Mu : Cmd n m -> Term n m
    Bool : Term n m
    True : Term n m
    False : Term n m
    Ty : Term n m
    Fun : Term n m -> Term n m -> Term n m
    Lam : Cmd n m -> Term n m

    SigmaP : Term n m -> Term n m -> Term n m
    MkSigmaP : Term n m -> Term n m -> Term n m

    SigmaN : Term n m -> Term n m -> Term n m
    CoMatchSigmaN : Cmd n m -> Cmd n m  -> Term n m

  data CoTerm : Ctx -> Ctx -> Type where
    CoVar : Elem s m -> CoTerm n m
    MuT : Cmd n m -> CoTerm n m
    IfThenElse : Cmd n m -> Cmd n m -> CoTerm n m
    App : Term n m -> CoTerm n m -> CoTerm n m
    MatchSigmaP : Cmd n m -> CoTerm n m
    FstSigmaN : CoTerm n m -> CoTerm n m
    SndSigmaN : CoTerm n m -> CoTerm n m


infixl 5 ::>
infixl 5 <::

--data Ctx : Type where
--  Nil : Ctx
--  (<::) : Ctx -> Term -> Ctx
--  (::>) : Ctx -> Term -> Ctx

--subst1 : Term n m -> Term -> Term
--
--subst1' : CoTerm -> Term -> Term

mutual
--  data WfC : Type where
--    WfNil : WfC []
--    WfConsL : WfC c -> DerivTerm c t Ty -> WfC (c <:: t)
--    WfConsR : WfC c -> DerivTerm c t Ty -> WfC (c ::> t)

  data DerivCmd : Cmd n m -> Type where
    CutD : DerivTerm c t ty -> DerivCoTerm c m ty -> DerivCmd c (C t m)

  data DerivTerm : Ctx -> Term n m -> Term n m -> Type where
    DVar : Elem ty ctx -> WfC ctx -> DerivTerm ctx t ty
    DBool : WfC ctx  -> DerivTerm c Bool Ty
    DTrue : WfC ctx  -> DerivTerm c True Bool
    DFalse : WfC ctx -> DerivTerm c False Bool
    DTy : WfC ctx -> DerivTerm c Ty Ty
    DMu : DerivCmd (ctx ::> m) c -> DerivTerm ctx (Mu c) m

    DFun : DerivTerm ctx a Ty -> DerivTerm (ctx <:: a) b Ty -> DerivTerm ctx (Fun a b) Ty

    DLam : DerivCmd (ctx <:: a ::> b) c -> DerivTerm ctx (Lam c) (Fun a b)

    DSigmaP : DerivTerm ctx a Ty -> DerivTerm (ctx <:: x) b Ty -> DerivTerm ctx (SigmaP a b) Ty

    DMkSigmaP : DerivTerm ctx t1 a -> DerivTerm ctx (SigmaP a b) Ty
            -> DerivTerm ctx t2 (subst1 t1 b) -> DerivTerm ctx (MkSigmaP t1 t2) (SigmaP a b)

    DSigmaN : DerivTerm ctx a Ty -> DerivTerm (ctx <:: x) b Ty -> DerivTerm ctx (SigmaN a b) Ty

    DCoMatch : DerivCmd (ctx ::> a) c1 -> DerivCmd (ctx ::> (subst1 (Mu c1) b)) c2
      -> DerivTerm ctx (CoMatchSigmaN c1 c2) (SigmaN a b)

  data DerivCoTerm : Ctx -> CoTerm -> Term -> Type where
    DCoVar : Elem ty ctx -> WfC ctx -> DerivCoTerm ctx m ty
    DIfThenElse : DerivCmd ctx c1 -> DerivCmd ctx c2 -> DerivCoTerm ctx (IfThenElse c1 c2) Bool
    DMuT : DerivCmd (ctx <:: m) c -> DerivCoTerm ctx (MuT c) m
    DMatchSigmaP : DerivCmd (ctx <:: a <:: b) cmd -> DerivTerm ctx (SigmaP a b) Ty
                -> DerivCoTerm ctx (MatchSigmaP cmd) (SigmaP a b)

    DApp : DerivTerm ctx t a -> DerivCoTerm ctx m (subst1 t b) -> DerivCoTerm ctx (App t m) (Fun a b)

    DFstSigmaN : DerivCoTerm ctx m a -> DerivCoTerm ctx (FstSigmaN m) (SigmaN a b)
    DSndSigmaN : DerivTerm ctx x (SigmaN a b)
              -> DerivCoTerm (ctx <:: x) c2 (subst1 (Mu (C x (FstSigmaN (CoVar 0)))) x)
              -> DerivCoTerm ctx (SndSigmaN m2) (SigmaN a b)
