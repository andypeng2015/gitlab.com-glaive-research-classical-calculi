module ExpSubst.Polymorphic.CBV.Pipeline.ParseTerm

import ExpSubst.Polymorphic.CBV.Term 
import ExpSubst.Polymorphic.CBV.Ty 
import ExpSubst.Polymorphic.CBV.Raw as Raw
import Ctxs.Ctx1 

public export
record SigCmd where 
  constructor SC
  ctxa : Ctx
  ctxb : Ctx
  ctxg : Ctx ctxa
  ctxd : Ctx ctxb
  cmd : Raw.Cmd


