module ExpSubst.Polymorphic.Polar.Pipeline.Parser.Parser

import ExpSubst.Polymorphic.Polar.Raw

import Frontend.Tokenizer
import Text.Parse
import Text.Bounds
import Data.List 
import Data.List1 

import ExpSubst.Polymorphic.Polar.Pipeline.Parser.Ty
--import ExpSubst.Polymorphic.Polar.Pipeline.Parser.Term
--import ExpSubst.Polymorphic.Polar.Pipeline.Parser.Common

import Ctxs.Ctx1 

public export
SigCmd : Type
--SigCmd = (String, Sig, Cmd)

-- Parse full expressions
--signatureCmd : Rule True SigCmd
--signatureCmd = do
--  name <- variable 
--  is TColon
--  sig <- signature
--  cmd <- cmd
--  pure (name, sig, cmd)

public export
parseLambda : List (Bounded Token) -> Either String Sig
parseLambda toks =
  case Core.parse signature () toks of
       (Left x) => Left (show x)
       (Right (x, y, [])) => pure y
       (Right (x, y, z)) => Left ("unconsumed input: " ++ show z)

--boundedToWithBounds : Bounded a -> WithBounds a
--boundedToWithBounds (B x NoBounds) = irrelevantBounds x
--boundedToWithBounds (B x (BS (P sl sc) (P el ec))) = MkBounded x False (MkBounds (cast sl) (cast sc) (cast el) (cast ec))
--
--total export
--parseLambda : List (Bounded Token) -> Either String SigCmd
--parseLambda toks =
--  case Core.parse signatureCmd (map boundedToWithBounds toks) of
--       (Left x) => Left (show x)
--       (Right (x, [])) => pure x
--       (Right (x, z)) => Left ("unconsumed input: " ++ show z)
