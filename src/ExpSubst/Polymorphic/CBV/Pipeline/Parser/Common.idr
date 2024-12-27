module ExpSubst.Polymorphic.CBV.Pipeline.Parser.Common

import Frontend.Tokenizer
import Text.Parse.Core

-- | Common
public export
0 Rule : Bool -> Type -> Type
Rule b t = Grammar b () Token String t

public export
variable : Rule True String
variable = terminal (\case (TStr p) => Just p ; _ => Nothing)

public export
token : Eq a => a -> Grammar True () a e ()
token x = terminal (\y => if x == y then Just () else Nothing)

