data CheckV : (gndn : DoubleCtx ls rs) -> (dtys : TriangTypes ls rs gndn.ctx1d) -> (k : Kind) -> Ty (ls, k, rs) -> Value {ls, rs} k gndn -> Type where
  YesV : (t : Value ls rs (Ctx gn dn) (gtys, dtys) ty)
      -> CheckV (Ctx gn dn) dtys k ty (forgetValue t)

data CheckT : (gndn : DoubleCtx ls rs) -> (dtys : TriangTypes ls rs gndn.ctx1d) -> (k : Kind) -> Ty (ls, k, rs) -> Term {ls, rs} k gndn -> Type where
  YesT : (t : Term ls rs (Ctx gn dn) (gtys, dtys) ty)
      -> CheckT (Ctx gn dn) dtys k ty (forgetTerm t)

data SynthC : (gndn : DoubleCtx ls rs) -> (dtys : TriangTypes ls rs gndn.ctx1d) -> (k : Kind) -> Match {ls, rs} k gndn -> Type where
  YesM : {gtys : TriangTypes ls rs gn} -> (ty : Ty (ls, k, rs))
      -> (t : CoTerm ls rs (Ctx gn dn) (gtys, dtys) ty) -> SynthC {ls, rs} (Ctx gn dn) dtys k (forgetMatch t)

data CheckCmd : (gndn : DoubleCtx ls rs) -> (dtys : TriangTypes ls rs gndn.ctx1d) -> (k : Kind) -> Cmd k dndn -> Type where
  YesC : {gtys : TriangTypes ls rs gn} -> (c : Cmd k ls rs (Ctx gn dn) (gtys, dtys)) -> CheckCmd (Ctx gn dn) dtys k (forgetCmd c)
