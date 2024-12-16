module Frontend.Lambda

-- untyped lambda calculus
public export
data LC : Type where
  Var : String -> LC
  Abs : String -> LC -> LC
  App : LC -> LC -> LC

%default total

export
Show LC where
  showPrec d (App e1 e2) = showParens (d == App) (showPrec (User 0) e1 ++ " " ++ showPrec App e2)
  showPrec d (Abs v e) = showParens (d > Open) ("\\" ++ v ++ "." ++ show e)
  showPrec d (Var v) = v


