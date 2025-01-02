module ExpSubst.Polymorphic.CBV.Pipeline.Parser.Parser

import ExpSubst.Polymorphic.CBV.Raw

import Frontend.Tokenizer
import Text.Parser
import Text.Bounds
import Data.List 

import ExpSubst.Polymorphic.CBV.Pipeline.Parser.Ty
import ExpSubst.Polymorphic.CBV.Pipeline.Parser.Term
import ExpSubst.Polymorphic.CBV.Pipeline.Parser.Common

import Ctxs.Ctx1 

public export
SigCmd : Type
SigCmd = (String, Sig, Cmd)

-- Parse full expressions
signatureCmd : Rule True SigCmd
signatureCmd = do
  name <- variable 
  is TColon
  sig <- signature
  cmd <- cmd
  pure (name, sig, cmd)


boundedToWithBounds : Bounded a -> WithBounds a
boundedToWithBounds (B x NoBounds) = irrelevantBounds x
boundedToWithBounds (B x (BS (P sl sc) (P el ec))) = MkBounded x False (MkBounds (cast sl) (cast sc) (cast el) (cast ec))

total export
parseLambda : List (Bounded Token) -> Either String SigCmd
parseLambda toks =
  case Core.parse signatureCmd (map boundedToWithBounds toks) of
       (Left x) => Left (show x)
       (Right (x, [])) => pure x
       (Right (x, z)) => Left ("unconsumed input: " ++ show z)
