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
import ExpSubst.Polymorphic.Polar.Kind

--%default total


-- Judgements
public export
cmd : (k : Kind) -> Rule True (Cmd k)
value : (k : Kind) -> Rule True (Value k)
term  : (k : Kind) -> Rule True (Term k)
match : (k : Kind) -> Rule True (CoTerm k)

-- Commands
cut : (k : Kind) -> Rule True (Cmd k)
letE : (k : Kind) -> Rule True (Cmd k)
withE : (k : Kind) -> Rule True (Cmd k)

--letRec : Rule True Cmd

bindCmd : (k : Kind) -> Rule True (String, Ty k, Cmd k)
bindCmd k = do
  s <- parensExpr (namedTy True k)
  cmd <- cmd k
  pure (fst s, snd s, cmd)

varCmd : (k : Kind) -> Rule True (Cmd k)
varCmd k = do
  v <- variable
  pure (VarC v)

-- Terms
val : (k : Kind) -> Rule True (Term k)
val k = do
  v <- value k
  pure (Val v)

mu : (k : Kind) -> Rule True (Term k)
mu k = do
  is TMu
  annot <- parensExpr (namedTy True k)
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
pairs Set = do
  x <- parensExpr $ sepBy1 (is TTen) (value Set)
  pure (Pairs $ forget x)
pairs Op = do
  x <- parensExpr $ sepBy1 (is TPipe) (value Op)
  pure (Pairs $ forget x)

one : (k : Kind) -> Rule True (Value k)
one k = do
  kindTok k TTriv (TStr "T")
  pure Triv

neg : (k : Kind) -> Rule True (Value k)
neg k = let (op ** prf) = dual k in
  do
    is TNeg
    v <- value op
    pure (Neg prf v)

inMu : (k : Kind) -> Rule True (Value k)
inMu k = do
  is TIn
  v <- value k
  pure (In v)

--fixv : Rule True Value

pack : (k : Kind) -> Rule True (Value k)
pack k = do
  t <- topExpr True k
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
  annot <- parensExpr (namedTy True k)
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
  annot <- parensExpr (sepBy1 (is TComma) (namedTy True k))
  cmd <- cmd k
  pure (Split (forget annot) cmd)

out : (k : Kind) -> Rule True (CoTerm k)
out k = do
  c <- cmd k
  pure (Out ?outHole ?outHole2 c)

unpack : (k : Kind) -> Rule True (CoTerm k)
unpack k = do
  c <- cmd k
  pure (Unpack ?unpackHole ?unpackHole2 c)

-- Judgements
cmd k = Try (cut k)
  <|> Try (letE k)
  <|> varCmd k
--  <|> withE k

--  <|> letRec

value k
      = one k
    <|> var k
    <|> inl k
    <|> inr k
    <|> pairs k
    <|> inMu k
    <|> neg k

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

letE k = do
  is TLet
  arg <- parensExpr (namedTy True k)
  is LTEqual
  v <- value k
  is LTIn
  c <- parensExpr (cmd k)
  pure $ Let arg v c

withE k = do
  c <- cmd k
  is TWith
  arg <- parensExpr (namedTy True k)
  is LTEqual
  v <- match k
  pure $ With1 c arg v
