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

bindCmd : Rule True (String, Ty, Cmd)
bindCmd = do 
  s <- parensExpr (namedTy True) 
  cmd <- cmd
  pure (fst s, snd s, cmd)

-- Terms
val : Rule True Term 
val = do 
  v <- value 
  pure (Val v)
  
mu : Rule True Term
mu = do 
  is TMu
  annot <- parensExpr (namedTy True)
  is TDot
  cmd <- parensExpr cmd 
  pure (Mu annot cmd)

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

pairs : Rule True Value 
pairs = do 
  x <- parensExpr $ sepBy1 (is TTen) value
  pure (Pairs $ forget x)

triv : Rule True Value 
triv = do 
  is TTriv
  pure Triv 

inMu : Rule True Value 
inMu = do 
  is TIn 
  v <- value 
  pure (In v)

lam : Rule True Value 
lam = do 
  c <- cmd
  pure (Lam ?x ?o c)

--fixv : Rule True Value 

pack : Rule True Value 
pack = do 
  t <- topExpr True 
  v <- value 
  pure (Pack t v)

-- CoTerms
covar : Rule True CoTerm 
covar = do 
  v <- variable 
  pure (CoVar v)

-- empty : Rule True CoTerm

mut : Rule True CoTerm
mut = do 
  is TMuBar
  annot <- parensExpr (namedTy True)
  is TDot
  cmd <- parensExpr cmd 
  pure (Mut annot cmd)

matchSum : Rule True CoTerm
matchSum = do 
  is TCase
  cmds <- many bindCmd
  pure (Case cmds)

-- TODO: allow for 0 tensor inputs
matchTen : Rule True CoTerm
matchTen = do 
  is TSplit
  annot <- parensExpr (sepBy1 (is TComma) (namedTy True))
  cmd <- cmd 
  pure (Split (forget annot) cmd)

appC : Rule True CoTerm
appC = do 
  arg <- value
  is TDot
  out <- coterm
  pure (AppC arg out)

out : Rule True CoTerm
out = do
  c <- cmd 
  pure (Out ?n ?k c)

unpack : Rule True CoTerm
unpack = do
  c <- cmd 
  pure (Unpack ?ns ?ks c)

-- Judgements
cmd = cut
  <|> letE
--  <|> letRec

value = var
    <|> inl 
    <|> inr 
    <|> pairs 
    <|> triv 
    <|> inMu
--    <|> lam 
--    <|> pack 
--    <|> fixv 

term = val
   <|> mu

coterm = covar
      <|> mut
      <|> parensExpr appC
      <|> matchTen
      <|> matchSum
--      <|> out
--      <|> unpack
--      <|> empty

-- Commands
cut = do
  t <- term
  is TAssign
  m <- coterm
  pure (C t m)

letE = do
  is TLet
  arg <- parensExpr (namedTy True)
  is LTEqual
  v <- value
  is LTIn
  c <- parensExpr cmd
  pure $ Let arg v c


