module Polymorphic.CBV.Pipeline.Run

import Polymorphic.CBV.Raw as Raw
import Polymorphic.CBV.Pipeline.ToDeBruijn
import Polymorphic.CBV.Ty
import Polymorphic.CBV.Named 
import Polymorphic.CBV.Term as Core
import Polymorphic.CBV.Reduction
import Ctxs.KNat
import Ctxs.KFin
import Ctxs.Run 

public export
data Result : Type where 
  Stuck : Core.Cmd a g b d -> Result
  Done : Core.Value a g b d -> Result
  Fail : String -> Result

public export
-- run a command with all contexts
go' : (cmd : Cmd) ->  (a, b : Names) -> (g : KList Name a) -> (d : KList Name b) -> Result 
go' c a b g d = case (checkCmd c a b g d) of
  (Left err) => Fail err
  (Right c) => case run (convert c) of 
    (Left x) => Stuck x
    (Right x) => Done x


public export
step : (cmd : Cmd) ->  (a, b : Names) -> (g : KList Name a) -> (d : KList Name b) -> Result 
step c a b g d = case (checkCmd c a b g d) of
  (Left err) => Fail err
  (Right c) => case reduce (convert c) of 
    (Ok2 x) => Stuck x 
    (Done x) => Done x 
    Stop2 => Stuck (convert c)

public export
-- run a command with only term contexts
go : Cmd -> (g : KList {b=Name} Name []) -> (d : KList {b=Name} Name []) -> Result 
go c g d = go' c [] [] g d
