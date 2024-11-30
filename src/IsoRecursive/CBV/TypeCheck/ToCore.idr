import Simple.CBV.Term
import Simple.CBV.Ty 
import Simple.CBV.TypeCheck.Derivation 
import Simple.CBV.ScopeCheck.Scoped
import Data.Vect 

fromVect : Vect n a -> List a 
fromVect [] = [] 
fromVect (x::xs) = x :: fromVect xs
{-}
mutual 
  convCmd : DerivCmd g gty d dty c -> Cmd (fromVect gty) (fromVect dty)    
  convCmd (C ug cg ud cd cgty cdty term coterm) 
    = let t = convTerm term in
      C ?convCmd_rhs_0 ?xls

  convTerm : DerivTerm g gty d dty t ty -> Term (fromVect gty) ty (fromVect dty)    

  convCoTerm : DerivCoTerm g gty d dty c ty -> CoTerm (fromVect gty) ty (fromVect dty)    
