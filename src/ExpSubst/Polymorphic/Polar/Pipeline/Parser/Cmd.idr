module ExpSubst.Polymorphic.Polar.Pipeline.Parser.Cmd 

import ExpSubst.Polymorphic.Polar.Pipeline.Parser.Common
import ExpSubst.Polymorphic.Polar.Pipeline.Parser.Ty

import ExpSubst.Polymorphic.Polar.Term
import ExpSubst.Polymorphic.Polar.Ty
import ExpSubst.Polymorphic.Polar.Raw as Raw

import Text.Parse.Core
import Text.Parse
import Text.Bounds
import Frontend.Tokenizer
import Data.List1 

--%default total

kindTok : Eq t => Kind -> t -> t -> Grammar True s t e ()
kindTok Set x y = readHead $ \h => if x == h then Right () else Left (Expected $ Right x)
kindTok Op x y  = readHead $ \h => if y == h then Right () else Left (Expected $ Right y)

-- Judgements
public export
cmd : (k : Kind) -> Rule True (Cmd k)
value : (k : Kind) -> Rule True (Value k)
term  : (k : Kind) -> Rule True (Term k)
match : (k : Kind) -> Rule True (CoTerm k)

-- Commands
cut : (k : Kind) -> Rule True (Cmd k)
letE : Rule True (Cmd Set)
withE : Rule True (Cmd Op)

--letRec : Rule True Cmd

bindCmd : (k : Kind) -> Rule True (String, Ty, Cmd k)
bindCmd k = do 
  s <- parensExpr (namedTy (True, k)) 
  cmd <- cmd k 
  pure (fst s, snd s, cmd)

-- Terms
val : (k : Kind) -> Rule True (Term k) 
val k = do 
  v <- value k 
  pure (Val v)
  
mu : (k : Kind) -> Rule True (Term k)
mu k = do 
  is TMu
  annot <- parensExpr (namedTy (True, k))
  is TDot
  cmd <- parensExpr (cmd k) 
  pure (Mu' annot cmd)

-- Values
var : (k : Kind) -> Rule True (Value k) 
var k = do 
  v <- variable 
  pure (Var v)
  
inl : (k : Kind) -> Rule True (Value k) 
inl k = do 
  is TLeft 
  v <- value k 
  pure (Inl v)

inr : (k : Kind) -> Rule True (Value k) 
inr k = do 
  is TRight 
  v <- value k 
  pure (Inr v)

pairs : (k : Kind) -> Rule True (Value k) 
pairs k = do 
  x <- parensExpr $ sepBy1 (is TTen) (value k)
  pure (Pairs $ forget x)

triv : (k : Kind) -> Rule True (Value k) 
triv k = do 
  is TTriv
  pure Triv 

inMu : (k : Kind) -> Rule True (Value k) 
inMu k = do 
  is TIn 
  v <- value k
  pure (In v)

--fixv : Rule True Value 

pack : (k : Kind) -> Rule True (Value k) 
pack k = do 
  t <- topExpr (True, k) 
  v <- value k
  pure (Pack t v)

-- CoTerms
covar : (k : Kind) -> Rule True (CoTerm k) 
covar k = do 
  v <- variable 
  pure (CoVar v)

-- empty : Rule True CoTerm

mut : (k : Kind) -> Rule True (CoTerm k)
mut k = do 
  is TMuBar
  annot <- parensExpr (namedTy (True, k))
  is TDot
  cmd <- parensExpr (cmd k) 
  pure (Mut annot cmd)

matchSum : (k : Kind) -> Rule True (CoTerm k)
matchSum k = do 
  is TCase
  cmds <- many (bindCmd k)
  pure (Case cmds)

-- TODO: allow for 0 tensor inputs
matchTen : (k : Kind) -> Rule True (CoTerm k)
matchTen k = do 
  is TSplit
  annot <- parensExpr (sepBy1 (is TComma) (namedTy (True, k)))
  cmd <- cmd k 
  pure (Split (forget annot) cmd)

out : (k : Kind) -> Rule True (CoTerm k)
out k = do
  c <- cmd k
  pure (Out ?n ?k c)

unpack : (k : Kind) -> Rule True (CoTerm k)
unpack k = do
  c <- cmd k
  pure (Unpack ?ns ?ks c)

-- Judgements
cmd Set = cut Set
  <|> letE
cmd k = cut k
--  <|> letRec

value k = 
        var k
    <|> inl k 
    <|> inr k 
    <|> pairs k 
    <|> triv k 
    <|> inMu k
--    <|> pack 
--    <|> fixv 

term k = val k
   <|> mu k

match k = covar k
      <|> mut k
      <|> matchTen k
      <|> matchSum k
--      <|> out
--      <|> unpack
--      <|> empty

-- Commands
cut k = do
  t <- term k
  kindTok k TAssign TAssignOp
  m <- match k
  pure (C t m)

letE = do
  is TLet
  arg <- parensExpr (namedTy (True, Set))
  is LTEqual
  v <- value Set
  is LTIn
  c <- parensExpr (cmd Set)
  pure $ Let arg v c

--withE = do 
--  is TWith


