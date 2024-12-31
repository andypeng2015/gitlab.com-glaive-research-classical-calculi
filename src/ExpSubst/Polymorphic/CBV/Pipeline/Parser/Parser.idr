module ExpSubst.Polymorphic.CBV.Pipeline.Parser.Parser

import ExpSubst.Polymorphic.CBV.Raw

import Frontend.Tokenizer
import Text.Parser
import Text.Bounds

import ExpSubst.Polymorphic.CBV.Pipeline.Parser.Ty
import ExpSubst.Polymorphic.CBV.Pipeline.Parser.Common


public export
SigCmd : Type
SigCmd = (Sig, Cmd)

-- Parse full expression
signatureCmd : Ty.Rule True SigCmd
signatureCmd = do
  sig <- signature
--  cmd <- cmd
  pure (sig, C (Val Triv) Empty)

boundedToWithBounds : Bounded a -> WithBounds a
boundedToWithBounds (B x NoBounds) = irrelevantBounds x
boundedToWithBounds (B x (BS (P sl sc) (P el ec))) = MkBounded x False (MkBounds (cast sl) (cast sc) (cast el) (cast ec))

total export
parseLambda : List (Bounded Token) -> Either String Sig
parseLambda toks =
  case Core.parse signature (map boundedToWithBounds toks) of
       (Left x) => Left (show x)
       (Right (x, [])) => pure x
       (Right (x, z)) => Left ("unconsumed input: " ++ show z)
