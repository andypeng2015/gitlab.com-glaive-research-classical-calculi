module ExpSubst.Polymorphic.CBV.Pipeline.Run

import ExpSubst.Polymorphic.CBV.Raw as Raw
import ExpSubst.Polymorphic.CBV.Pipeline.Parser.Term
import ExpSubst.Polymorphic.CBV.Pipeline.Parser.Ty
import ExpSubst.Polymorphic.CBV.Term as Core
import ExpSubst.Polymorphic.CBV.Ty as Core
import ExpSubst.Polymorphic.CBV.Pipeline.ScopeCheck

import Ctxs.Ctx1 

public export
data Result : Type where 
  Stuck : Core.Cmd g d -> Result
  Done : Core.Cmd g d -> Result
  Fail : String -> Result

partial -- TODO: weird partiality issue
Show Result where 
  showPrec d (Stuck x) = "Stuck " ++ show x 
  showPrec d (Done x) = "Done " ++ show x 
  showPrec d (Fail str) = "Fail " ++ str 

-- run a command with all contexts
public export
goRes : SigCmd -> Result 
goRes (SC a b g d c) = case (checkCmd c a b g d) of
  (Left err) => Fail err
  (Right c) => Done $ stepIter c

public export
go : SigCmd -> String 
go s = show $ goRes s