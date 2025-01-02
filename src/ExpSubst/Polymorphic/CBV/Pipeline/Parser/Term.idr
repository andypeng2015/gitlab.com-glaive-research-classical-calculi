module ExpSubst.Polymorphic.CBV.Pipeline.Parser.Term

import ExpSubst.Polymorphic.CBV.Pipeline.Parser.Common
import ExpSubst.Polymorphic.CBV.Pipeline.Parser.Ty

import ExpSubst.Polymorphic.CBV.Term
import ExpSubst.Polymorphic.CBV.Ty
import ExpSubst.Polymorphic.CBV.Raw as Raw

import Text.Parser
import Text.Bounds
import Text.Parser.Expression
import Frontend.Tokenizer


-- Judgements
public export
cmd : Rule True Cmd
value : Rule True Value
term : Rule True Term
coterm : Rule True CoTerm



-- Commands
cut : Rule True Cmd
letE : Rule True Cmd
letRec : Rule True Cmd

-- Terms
val : Rule True Term 
val = do 
  v <- value 
  pure (Val v)
  
mu : Rule True Term 
mu = ?what 

-- Values
var : Rule True Value 
var = do 
  v <- variable 
  pure (Var v)
  
inl : Rule True Value 
inl = do 
  is TLeft 
  v <- value 
  pure (Inl v)

inr : Rule True Value 
inr = do 
  is TRight 
  v <- value 
  pure (Inr v)

pair : Rule True Value 
pair = do 
  l <- value 
  is TPair
  r <- value 
  pure (Pair l r)

triv : Rule True Value 
triv = do 
  is TTriv
  pure Triv 

inFix : Rule True Value 
inFix = do 
  is TIn 
  v <- value 
  pure (In v)

lam : Rule True Value 

--fixv : Rule True Value 

pack : Rule True Value 

-- CoTerms
covar : Rule True CoTerm 
covar = do 
  v <- variable 
  pure (CoVar v)

empty : Rule True CoTerm
mut : Rule True CoTerm
matchTen : Rule True CoTerm
matchSum : Rule True CoTerm
appC : Rule True CoTerm
out : Rule True CoTerm
unpack : Rule True CoTerm

-- Judgements
cmd = cut
--  <|> letE
--  <|> letRec

value = var
--    <|> inl 
--    <|> inr 
--    <|> pair 
--    <|> triv 
--    <|> fixv 
--    <|> inFix 
--    <|> lam 
--    <|> pack 

term = val
--   <|> mu

coterm = covar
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
  is TAssign
  m <- coterm
  pure (C t m)

letE = do
  is LTLet
  argument <- namedTy True
  is LTEqual
  v <- value
  is LTIn
  c <- cmd
  pure $ Let argument v c


