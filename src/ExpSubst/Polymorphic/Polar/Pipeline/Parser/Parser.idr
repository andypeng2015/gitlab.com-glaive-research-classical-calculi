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


public export
record SigCmd where
  constructor Sig
  name : Name
  kind : Kind
  ctxg : CtxTy kind
  ctxd : CtxTy kind
  cmdRaw : Cmd kind

public export
Show SigCmd where
  show (Sig name kind ctxg ctxd cmdRaw) = show name ++ " : " ++ show cmdRaw

signatureCmd : Rule True SigCmd
signatureCmd = do
  name <- variable
  is TColon
  (k ** (lhs, rhs)) <- signature
  cmd <- cmd k
  pure (Sig name k lhs rhs cmd)

public export
topLevel : Rule True (List1 SigCmd)
topLevel = do
  cmds <- sepBy1 (is TPipe) signatureCmd
  pure (reverse cmds)

public export
parseLambda : List (Bounded Token) -> Either String (List1 SigCmd)
parseLambda toks =
  case Core.parse topLevel () toks of
       (Left x) => Left (show x)
       (Right (x, y, [])) => pure y
       (Right (x, y, z)) => Left ("unconsumed input: " ++ show z)
