module ExpSubst.Polymorphic.CBV.Pipeline.Parser.Term

import ExpSubst.Polymorphic.CBV.Pipeline.Parser.Common
import ExpSubst.Polymorphic.CBV.Pipeline.Parser.Ty

import ExpSubst.Polymorphic.CBV.Term 
import ExpSubst.Polymorphic.CBV.Ty 
import ExpSubst.Polymorphic.CBV.Raw as Raw

import Frontend.Tokenizer
import Text.Parse.Core


import Ctxs.Ctx1 

public export
record SigCmd where 
  constructor SC
  ctxa : Ctx 
  ctxb : Ctx
  ctxg : Ctx ctxa
  ctxd : Ctx ctxb
  cmd : Raw.Cmd

-- Judgements
value : Rule True Value
term : Rule True Term
coterm : Rule True CoTerm
cmd : Rule True Cmd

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
  token TLeft 
  v <- value 
  pure (Inl v)

inr : Rule True Value 
inr = do 
  token TRight 
  v <- value 
  pure (Inr v)

pair : Rule True Value 
pair = do 
  l <- value 
  token TPair
  r <- value 
  pure (Pair l r)

triv : Rule True Value 
triv = do 
  token TTriv
  pure Triv 

inFix : Rule True Value 
inFix = do 
  token TIn 
  v <- value 
  pure (In v)

lam : Rule True Value 

--fixv : Rule True Value 

pack : Rule True Value 

-- CoTerms
covar : Rule True CoTerm 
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
    <|> inl 
    <|> inr 
    <|> pair 
    <|> triv 
--    <|> fixv 
    <|> inFix 
    <|> lam 
    <|> pack 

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
  argument <- namedTy True 
  token LTEqual
  v <- value
  token LTIn
  c <- cmd
  pure $ Let argument v c


