module ExpSubst.Polymorphic.CBV.Pipeline.Parser.Common

import Frontend.Tokenizer
import Text.Parser

-- | Common
public export
0 Rule : Bool -> Type -> Type
Rule b t = Grammar () Token b t

public export
variable : Rule True String
variable = terminal "expected variable" (\case (TStr p) => Just p ; _ => Nothing)

public export
is : Eq tkn => tkn ->
        Grammar () tkn True ()
is k = terminal "Unrecognised input" $
    \t => if t == k
             then Just ()
             else Nothing

public export
parensExpr : Rule True a -> Rule True a
parensExpr expr = do
  is LParen
  e <- expr
  is RParen
  pure e
