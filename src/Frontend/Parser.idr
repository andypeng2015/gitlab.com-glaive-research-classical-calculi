module Frontend.Parser

import Polymorphic.CBV.Raw 

import Frontend.Tokenizer
import Text.Parse.Core

0 Rule : Bool -> Type -> Type
Rule b t = Grammar b () Token String t

variable : Rule True String
variable = terminal (\case (TStr p) => Just p ; _ => Nothing)

token : Eq a => a -> Grammar True () a e ()
token x = terminal (\y => if x == y then Just () else Nothing)

public export
Sig : Type 
Sig = (List (String, Ty), List (String, Ty))

public export
SigCmd : Type 
SigCmd = (Sig, Cmd)

-- Common
parensExpr : Rule True a -> Rule True a
parensExpr expr = do
  token LParen
  e <- expr
  token RParen
  pure e

-- Types
parseTy : Rule True Ty
parseTy = do 
  v <- variable 
  pure (TVar v)

namedTy : Rule True (String, Ty)
namedTy = do 
  name <- variable
  token TColon
  ty <- parseTy  
  pure (name, ty)

ctx : Rule False (List (String, Ty))
ctx = do 
  typs <- sepBy (token TComma) (parensExpr namedTy) 
  pure typs

-- | Signatures

-- Judgements
value : Rule False Value
term : Rule False Term
coterm : Rule False CoTerm
cmd : Rule True Cmd

-- Commands
cut : Rule True Cmd
letE : Rule True Cmd 
letRec : Rule True Cmd  

-- Terms
val : Rule False Term 
mu : Rule False Term 

-- Values
inl : Rule False Value 
inr : Rule False Value 
pair : Rule False Value 
triv : Rule False Value 
inFix : Rule False Value 
lam : Rule False Value 
fixv : Rule False Value 
pack : Rule False Value 

-- CoTerms
covar : Rule False CoTerm 
empty : Rule False CoTerm
mut : Rule False CoTerm
matchTen : Rule False CoTerm
matchSum : Rule False CoTerm
appC : Rule False CoTerm
out : Rule False CoTerm
unpack : Rule False CoTerm

-- Judgements
cmd = cut 
--  <|> letE
--  <|> letRec

--value = inl 
--    <|> inr 
--    <|> pair 
--    <|> triv 
--    <|> fixv 
--    <|> inFix 
--    <|> lam 
--    <|> pack 

--term = val 
--   <|> mu 

--coterm = covar 
--      <|> empty 
--      <|> mut 
--      <|> matchTen 
--      <|> matchSum 
--      <|> appC 
--      <|> out 
--      <|> unpack

-- Commands
cut = do 
  t <- term 
  token TAssign
  m <- coterm  
  pure (C t m)

letE = do
  token LTLet
  argument <- namedTy
  token LTEqual
  v <- value
  token LTIn
  c <- cmd
  pure $ Let argument v c

-- Terms

-- Values

-- CoTerms 

-- Full expressions

signature : Rule True Sig
signature = do 
  lhs <- ctx
  token TPipe --TTurnstile 
  rhs <- ctx
  pure (lhs, rhs)

signatureCmd : Rule True SigCmd
signatureCmd = do 
  sig <- signature 
--  cmd <- cmd 
  pure (sig, C (Val Triv) Empty)

export
parseLambda : List (Bounded Token) -> Either String SigCmd
parseLambda toks =
  case Core.parse signatureCmd () toks of
       (Left x) => Left (show x)
       (Right (x, y, [])) => pure y
       (Right (x, y, z)) => Left ("unconsumed input: " ++ show z)
