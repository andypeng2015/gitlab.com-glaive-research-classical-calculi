module ExpSubst.Polymorphic.Polar.Pipeline.Parser.Parser

import ExpSubst.Polymorphic.Polar.Raw

import Frontend.Tokenizer
import Text.Parse
import Text.Bounds
import Data.List
import Data.List1

import ExpSubst.Polymorphic.Polar.Ty
import ExpSubst.Polymorphic.Polar.Kind
import ExpSubst.Polymorphic.Polar.Raw
import ExpSubst.Polymorphic.Polar.Pipeline.Parser.Ty
import ExpSubst.Polymorphic.Polar.Pipeline.Parser.Cmd
--import ExpSubst.Polymorphic.Polar.Pipeline.Parser.Common

import Ctxs.Ctx1

--%default total

public export
SigCmd : Type
SigCmd = (k ** (Name, CtxTy k, CtxTy k, Cmd k))

signatureCmd : Rule True SigCmd
signatureCmd = do
  name <- variable
  is TColon
  (k ** (lhs, rhs)) <- signature
  cmd <- cmd k
  pure (k ** (name, lhs, rhs, cmd))

public export
parseLambda : List (Bounded Token) -> Either String SigCmd
parseLambda toks =
  case Core.parse (signatureCmd) () toks of
       (Left x) => Left (show x)
       (Right (x, y, [])) => pure y
       (Right (x, y, z)) => Left ("unconsumed input: " ++ show z)
