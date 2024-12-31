||| A lambda calculus parser
module Frontend.Tokenizer

import Text.Parse.Manual
import Derive.Prelude
import Data.String
import Data.Vect

%default total
%language ElabReflection

public export
data Token
  = TInt Integer
  | TStr String
  | LParen
  | RParen
  | TLam
  | TColon
  | TZero
  | TOne
  | TDot
  | TPipe
  | TTurnstile
  | TComma
  | LTLet
  | LTEqual
  | LTIn
  | TCut
  | TPlus
  | TTen
  | TFun
  | TAssign
  | TMu
  | TExists
  | TDash
  | TSwirl
  | TLessThan
  | TGreaterThan

%runElab derive "Token" [Show,Eq,Ord]

export
Interpolation Token where
  interpolate (TInt i) = show i
  interpolate (TStr str) = str
  interpolate LParen = "("
  interpolate RParen = ")"
  interpolate TLam = "λ"
  interpolate TTurnstile = ":-"
  interpolate TColon = ":"
  interpolate TDot = "."
  interpolate TPipe = "|"
  interpolate TComma = ","
  interpolate TCut = "C"
  interpolate LTLet = "let"
  interpolate LTEqual = "<="
  interpolate LTIn = "in"
  interpolate TAssign = "=:"
  interpolate TZero = "0"
  interpolate TOne = "1"
  interpolate TPlus = "+"
  interpolate TTen = "*"
  interpolate TFun = "~>"
  interpolate TMu = "Mu"
  interpolate TExists = "∃"
  interpolate TDash = "-"
  interpolate TSwirl = "~"
  interpolate TLessThan = "<"
  interpolate TGreaterThan = ">"

export
tokFromChar : Char -> Maybe Token
tokFromChar '('   = Just LParen
tokFromChar ')'   = Just RParen
tokFromChar '|'   = Just TPipe
tokFromChar ':'   = Just TColon
tokFromChar ','   = Just TComma
tokFromChar '?'   = Just TTurnstile
tokFromChar '.'   = Just TDot
tokFromChar '+'   = Just TPlus
tokFromChar '*'   = Just TTen
tokFromChar '1'   = Just TOne
tokFromChar '0'   = Just TZero
tokFromChar '∃'   = Just TExists
tokFromChar 'μ'   = Just TMu
tokFromChar 'λ'   = Just TLam
tokFromChar '-'   = Just TDash
tokFromChar n     = Nothing

export
fromString : String -> Token
fromString "("   = LParen
fromString ")"   = RParen
fromString "lam" = TLam
fromString "|"   = TPipe
fromString ":-"  = TTurnstile
fromString ":"   = TColon
fromString "0"   = TZero
fromString "1"  = TOne
fromString "."  = TDot

fromString n = case parseInteger n of
                    Just i => TInt i
                    Nothing => TStr n

public export
0 Err' : Type -> Type
Err' t = ParseError t Void

public export
0 Err : Type
Err = Err' Token

isEnder : Char -> Bool
isEnder '(' = True
isEnder ')' = True
isEnder ':' = True
isEnder '|' = True
isEnder _ = False

lit :
     (st : SnocList (Bounded Token))
  -> (start,cur : Position)
  -> (acc : Integer)
  -> (rest : List Char)
  -> Either (Bounded Err) (List $ Bounded Token)

tok :
     (st : SnocList (Bounded Token))
  -> (cur : Position)
  -> (rest : List Char)
  -> Either (Bounded Err) (List $ Bounded Token)

ident :
     (st : SnocList (Bounded Token))
  -> (start, cur : Position)
  -> (acc : List Char) -- current string we are building for the identifier
  -> (rest : List Char)
  -> Either (Bounded Err) (List $ Bounded Token)
ident st start cur acc [] = Right $ st <>> [bounded (TStr (pack acc)) start cur]
ident st start cur acc (x :: xs) =
  if isSpace x || isEnder x
     then tok (st :< bounded (TStr (pack (reverse acc))) start cur) cur (x :: xs)
     else if isAlphaNum x
     then ident st start (incCol cur) (x :: acc) xs
     else Left $ (oneChar (Unknown . Left $ show x) cur)

lit st s c n []        = Right $ st <>> [bounded (TInt n) s c]
lit st s c n (x :: xs) =
  if isDigit x
     then lit st s (incCol c) (n*10 + cast (digit x)) xs
     else tok (st :< bounded (TInt n) s c) c (x::xs)

tok st c ('l' :: 'a' :: 'm' :: xs) = tok (st :< bounded TLam c (addCol 3 c)) (addCol 3 c) xs
tok st c ('~' :: '>' :: xs)
  = tok (st :< bounded TFun c (addCol 2 c)) (addCol 2 c) xs
tok st c (':' :: '-' :: xs)
  = tok (st :< bounded TTurnstile c (addCol 2 c)) (addCol 2 c) xs
tok st c ('.' :: xs) = tok (st :< bounded TDot c (incCol c)) (incCol c) xs
tok st c (x :: xs) =
  if isSpace x then tok st (incCol c) xs
  else if isDigit x then lit st c (incCol c) (cast $ digit x) xs
  else case tokFromChar x of
            Nothing => ident st c (incCol c) [x] xs
            Just t => tok (st :< oneChar t c) (incCol c) xs
tok st c []        = Right $ st <>> []

export
tokenise : List Char -> Either (Bounded Err) (List (Bounded Token))
tokenise = tok [<] begin

export
printRes : String -> Either (Bounded Err) (List $ Bounded Token) -> String
printRes _ (Right ts) = unlines $ (\(B t bs) => "\{bs}: \{t}") <$> ts
printRes s (Left b) =
  uncurry (printParseError s) (virtualFromBounded b)

export
lexAndPrint : String -> IO ()
lexAndPrint s = putStrLn $ printRes s (tok [<] begin $ unpack s)

