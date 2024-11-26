{-}


ImpL : {a, b : Ty} -> Cmd (b::g) d -> Cmd g (a::d) ->  Cmd ((a ~> b) :: g) d
ImpL c1 c2 = 
  C (Var Here) 
    (CoVal $ AppC (?wkL $ Mu c2) (?upL $ MutN c1))
