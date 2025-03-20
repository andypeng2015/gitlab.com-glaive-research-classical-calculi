module ExpSubst.Polymorphic.Polar.Derivation

import ExpSubst.Polymorphic.Polar.Scoped
import ExpSubst.Polymorphic.Polar.Kind
import Data.List.Elem
import Ctxs.Foc
import Ctxs.FocQuant

public export
Scope : TCtx -> (String, Kind) -> TCtx -> Type
Scope g rec d = Ty g (snd rec) d

public export
data AllCtx1 : (0 p : List x -> a -> List x -> Type) -> Ctx1 a (ls, rs) -> Type where
  Nil : AllCtx1 p Nil
  (::) : {0 xs : Ctx1 a (ls, rs)} -> p ls x rs -> AllCtx1 p xs -> AllCtx1 p (x :: xs)
  (::<) : {0 xs : Ctx1 a (ls, rs)} -> (x : a) -> AllCtx1 p xs -> AllCtx1 p (x ::< xs)
  (::>) : {0 xs : Ctx1 a (ls, rs)} -> (x : a) -> AllCtx1 p xs -> AllCtx1 p (x ::> xs)

public export
Ty' : (g, d : TCtx) -> Kind -> Type
Ty' g d k = Ty g k d

public export
CtxTy : Ctx ls rs -> Type
CtxTy ctx = (AllCtx1 Scope ctx.ctxg, AllFoc (Ty' ls rs) ctx.foc, AllCtx1 Scope ctx.ctxd)


public export
data AllCover : (g1, g2, g3 : AllCtx1 p ctx1) -> Type where
--  Stop : AllCover [] [] []
--  PlusOneL : {o : TCtx} -> AllCover g1 g2 g3 -> AllCover (a ::< g1) (a ::< g2) (a ::< g3)
--  PlusOneR : {o : TCtx} -> AllCover g1 g2 g3 -> AllCover (a ::> g1) (a ::> g2) (a ::> g3)
--  Left : {o : TCtx} -> AllCover g1 g2 g3 -> AllCover (s :: g1) g2 (s :: g3 )
--  Right : {o : TCtx} -> AllCover g1 g2 g3  -> AllCover g1 (s :: g2) (s :: g3)
--  Both : {o : TCtx} -> AllCover g1 g2 g3 -> AllCover (s :: g1) (s :: g2) (s :: g3)

mutual
  public export
  data Cmd :  (ctx : Ctx ls rs) -> CtxTy ctx -> Scoped.Cmd ctx -> Type where
    Cut : Term  (C g1 (Yes k) d1) (gtys1, tya, dtys1) trm
       -> Match (C g2 (Yes k) d2) (gtys2, tya, dtys2) match
       -> (covg : IxCover g1 g2 g) -> (covd : IxCover d1 d2 d)
--       -> (ixcovg : AllCover gtys1 gtys2 gtys)
--       -> (ixcovd : AllCover dtys1 dtys2 dtys)
       -> Cmd (C g No d) (gtys, No, dtys) (Cut covg covd trm match)

  public export
  data Term : (ctx : Ctx ls rs) -> CtxTy ctx -> Scoped.Term ctx -> Type where
    Val : Value (C gns (Yes k) dns) (gtys, Yes tya, dtys) val
       -> Term (C gns (Yes k) dns) (gtys, Yes tya, dtys) (Val trm)
    Mu  : (s : String) -> {0 cmd : Cmd (C gns No ((s, k) :: dns))}
       -> Cmd (C gns No ((s, k) :: dns)) (gtys, No, ((tya) :: dtys)) cmd
       -> Term (C gns (Yes k) dns) (gtys, Yes tya, dtys) (Mu s cmd)

  public export
  data Value : (ctx : Ctx ls rs) -> CtxTy ctx -> Scoped.Value ctx -> Type where
    Var : Value (C [(s, k)] (Yes k) []) ([ty], Yes ty, []) Var
    Pair  : Value (C gns (Yes k) dns) (gtys, Yes tya, dtys) val1
         -> Value (C gns (Yes k) dns) (gtys, Yes tyb, dtys) val2
         -> Value (C gns (Yes k) dns) (gtys, (Yes $ Mult tya tyb), dtys) (Pair covl covr val1 val2)
    Inl   : Value (C gns (Yes k) dns) (gtys, Yes tya, dtys) val1 -> Value (C gns (Yes k) dns) (gtys, Yes (Add tya tyb), dtys) (Inl val1)
    Inr   : Value (C gns (Yes k) dns) (gtys, Yes tyb, dtys) val2 -> Value (C gns (Yes k) dns) (gtys, Yes (Add tya tyb), dtys) (Inr val2)
    Triv  : Value (C [] (Yes k) []) ([], Yes tya, []) Triv

    In : Value (C gns (Yes Set) dns) (gtys, Yes (subst1t ty (MuT s ty)), dtys) val
      -> Value  (C gns (Yes Set) dns) (gtys, Yes (MuT s ty), dtys) (In val)
    Pack  : (a : Ty ls Set rs) -> Value (C g (Yes Set) d) (gtys, Yes (subst1t f a), dtys) val
        -> Value (C g (Yes Set) d) (gtys, Yes (Exists k f), dtys) (Pack ty val)

  public export
  data Match : (ctx : Ctx ls rs) -> CtxTy ctx -> Scoped.Match ctx -> Type where
    Unpack : Cmd {ls=(tyVar, Set) :: ls}
                (C ((trmVar, Set) :: ((tyVar, Set) ::< g)) No ((tyVar, Set) ::< d))
                (ty :: ((tyVar, Set) ::< gtys), No, (tyVar, Set) ::< dtys) cmd
      -> Match {ls} (C g (Yes Set) d) (gtys, Yes (Exists tyVar ty), dtys) (Unpack trmVar tyVar cmd)

{-
--    Out   : DerivCmd ks (subst1t f (Fix f) :: g) d cmd -> DerivCoTerm ks g d (Out cmd) (Fix f)
    Out   : Cmd ks (subst1t f (Fix f) :: g) d -> CoTerm ks g (Fix f) d
    Iter  : Cmd ks (subst1t f b :: g) d -> CoTerm ks g (Fix f) d
    Iter' : Cmd ks (subst1t f b :: g) (b::d) -> CoTerm ks g (Fix f) d
    -- this version might actually be inferrable?

    CoIter : Cmd ks (b::g) (subst1t f b :: d) -> CoTerm ks g (Fix f) d
--  Figure 3.2: iteration https://repository.ubn.ru.nl/bitstream/handle/2066/190323/190323.pdf
-}