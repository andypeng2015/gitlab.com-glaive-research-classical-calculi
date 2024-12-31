module ExpSubst.Polymorphic.CBV.Pipeline.Parser.Term

import ExpSubst.Polymorphic.CBV.Pipeline.Parser.Common
import ExpSubst.Polymorphic.CBV.Pipeline.Parser.Ty

import ExpSubst.Polymorphic.CBV.Term
import ExpSubst.Polymorphic.CBV.Ty
import ExpSubst.Polymorphic.CBV.Raw as Raw


import Ctxs.Ctx1


public export
record SigCmd where
  constructor SC
  ctxa : Ctx
  ctxb : Ctx
  ctxg : Ctx ctxa
  ctxd : Ctx ctxb
  cmd : Raw.Cmd

  {-

-- Judgements
value : Rule False Value
module ExpSubst.Polymorphic.CBV.Pipeline.Parser.Term

import ExpSubst.Polymorphic.CBV.Pipeline.Parser.Common
import ExpSubst.Polymorphic.CBV.Pipeline.Parser.Ty

import ExpSubst.Polymorphic.CBV.Term
import ExpSubst.Polymorphic.CBV.Ty
import ExpSubst.Polymorphic.CBV.Raw as Raw


import Ctxs.Ctx1


public export
record SigCmd where
  constructor SC
  ctxa : Ctx
  ctxb : Ctx
  ctxg : Ctx ctxa
  ctxd : Ctx ctxb
  cmd : Raw.Cmd

  {-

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
  argument <- namedTy True
  token LTEqual
  v <- value
  token LTIn
  c <- cmd
  pure $ Let argument v c

-- Terms

-- Values

-- CoTerms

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
  argument <- namedTy True
  token LTEqual
  v <- value
  token LTIn
  c <- cmd
  pure $ Let argument v c

-- Terms

-- Values

-- CoTerms

