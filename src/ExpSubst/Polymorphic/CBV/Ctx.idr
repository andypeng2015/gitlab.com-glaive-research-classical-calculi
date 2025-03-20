module ExpSubst.Polymorphic.CBV.Ctx

import Ctxs.Ctx1

public export
Name : Type
Name = String

-- Type context
public export
Ctx : Type
Ctx = List Name

-- Term context
public export
Ctx1 : Ctx -> Type
Ctx1 = Ctx1 Name

-- Type-imports context
public export
HCtx : Ctx -> Ctx -> Type
HCtx n m = List (Ctx1 n, Ctx1 m)

-- Term-imports context
public export
Ctx2 : {n, m : Ctx} -> HCtx n m -> Type
Ctx2 c = Ctx1 (Ctx1 n, Ctx1 m) c
