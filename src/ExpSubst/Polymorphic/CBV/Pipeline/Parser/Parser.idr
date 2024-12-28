module ExpSubst.Polymorphic.CBV.Pipeline.Parser.Parser

import ExpSubst.Polymorphic.CBV.Raw

import Frontend.Tokenizer
import Text.Parse.Core

import ExpSubst.Polymorphic.CBV.Pipeline.Parser.Ty
import ExpSubst.Polymorphic.CBV.Pipeline.Parser.Common


public export
SigCmd : Type
SigCmd = (Sig, Cmd)

-- Parse full expression
signatureCmd : Rule True SigCmd
signatureCmd = do
  sig <- signature
--  cmd <- cmd
  pure (sig, C (Val Triv) Empty)

total export
parseLambda : List (Bounded Token) -> Either String Sig
parseLambda toks =
  case Core.parse signature () toks of
       (Left x) => Left (show x)
       (Right (x, y, [])) => pure y
       (Right (x, y, z)) => Left ("unconsumed input: " ++ show z)
