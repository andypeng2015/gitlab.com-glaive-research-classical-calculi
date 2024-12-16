module Frontend.Parser

import Frontend.Lambda
import Frontend.Tokenizer
import Text.Parse.Core

0 Rule : Bool -> Type -> Type
Rule b t = Grammar b () Token String t

variable : Rule True String

abstraction : Rule True LC

fullExpr : Rule True LC

application : LC -> Rule True LC

applicationHelp : LC -> Rule False LC

token : Eq a => a -> Grammar True () a e ()
token x = terminal (\y => if x == y then Just () else Nothing)

abstraction = do
  token TLam
  arg <- variable
  token TDot
  e <- fullExpr
  pure $ Abs arg e

parensExpr : Rule True LC
parensExpr = do
  token LParen
  e <- fullExpr
  token RParen
  pure e

variable = terminal (\case (TStr p) => Just p ; _ => Nothing)

simpleExpr : Rule True LC
simpleExpr =
  abstraction <|> Var <$> variable <|> parensExpr

application fn = do
  arg <- simpleExpr
  applicationHelp $ App fn arg

applicationHelp fn = application fn <|> pure fn

fullExpr = do
  e <- simpleExpr
  application e <|> pure e

export
parseLambda : List (Bounded Token) -> Either String LC
parseLambda toks =
  case Core.parse (fullExpr ) () toks of
       (Left x) => Left (show x)
       (Right (x, y, [])) => pure y
       (Right (x, y, z)) => Left ("unconsumed input: " ++ show z)

