
mutual
  data Cmd : Type where
    C : Term -> CoTerm -> Cmd

  data Term : Type where
    Var : Nat -> Term
    Mu : Cmd -> Term
    Bool : Term
    True : Term
    False : Term
    Ty : Term
    Fun : Term -> Term -> Term
    Lam : Cmd -> Term

    SigmaP : Term -> Term -> Term
    MkSigmaP : Term -> Term -> Term

  data CoTerm : Type where
    CoVar : Nat -> CoTerm
    MuT : Cmd -> CoTerm
    IfThenElse : Cmd -> Cmd -> CoTerm
    App : Term -> CoTerm -> CoTerm
    MatchSigmaP : Cmd -> CoTerm

infixl 5 ::>
infixl 5 <::

data Ctx : Type where
  Nil : Ctx
  (<::) : Ctx -> Term -> Ctx
  (::>) : Ctx -> Term -> Ctx

data Elem : Term -> Ctx -> Type where

subst1 : Term -> Term -> Term

mutual
  data WfC : Ctx -> Type where
    WfNil : WfC []
    WfConsL : WfC c -> DerivTerm c t Ty -> WfC (c <:: t)
    WfConsR : WfC c -> DerivTerm c t Ty -> WfC (c ::> t)

  data DerivCmd : Ctx -> Cmd -> Type where
    CutD : DerivTerm c t ty -> DerivCoTerm c m ty -> DerivCmd c (C t m)

  data DerivTerm : Ctx -> Term -> Term -> Type where
    DVar : Elem ty ctx -> WfC ctx -> DerivTerm ctx t ty
    DBool : WfC ctx -> DerivTerm c Bool Ty
    DTrue : WfC ctx -> DerivTerm c True Bool
    DFalse : WfC ctx -> DerivTerm c False Bool
    DTy : WfC ctx -> DerivTerm c Ty Ty
    DMu : DerivCmd (ctx ::> m) c -> DerivTerm ctx (Mu c) m
    DFun : DerivTerm ctx a Ty -> DerivTerm ctx b Ty -> DerivTerm ctx (Fun a b) Ty
    DLam : DerivCmd (ctx <:: a ::> b) c -> DerivTerm ctx (Lam c) (Fun a b)

    DSigma : DerivTerm ctx a Ty -> DerivTerm (ctx <:: x) b Ty -> DerivTerm ctx (SigmaP a b) Ty

    DMkSigma : DerivTerm ctx t1 a -> DerivTerm ctx (SigmaP a b) Ty
            -> DerivTerm ctx t2 (subst1 t1 b) -> DerivTerm ctx (MkSigmaP t1 t2) (SigmaP a b)

  data DerivCoTerm : Ctx -> CoTerm -> Term -> Type where
    DCoVar : Elem ty ctx -> WfC ctx -> DerivCoTerm ctx m ty
    DIfThenElse : DerivCmd ctx c1 -> DerivCmd ctx c2 -> DerivCoTerm ctx (IfThenElse c1 c2) Bool
    DMuT : DerivCmd (ctx <:: m) c -> DerivCoTerm ctx (MuT c) m
    DApp : DerivTerm ctx t a -> DerivCoTerm ctx m b -> DerivCoTerm ctx (App t m) (Fun a b)
    DMatchSigmaP : DerivCmd (ctx <:: a <:: b) cmd -> DerivTerm ctx (SigmaP a b) Ty
                -> DerivCoTerm ctx (MatchSigmaP cmd) (SigmaP a b)
