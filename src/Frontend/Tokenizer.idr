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
  | TDot
  | TPipe
  | TTurnstile
  | TTurnstileOp
  | TComma
  | TLet
  | LTEqual
  | LTIn
  | TCut
  | TPlus
  | TTen
  | TAssign
  | TAssignOp
  | TMu
  | TMuBar
  | TExists
  | TDash
  | TSwirl
  | TLessThan
  | TWith
  | TGreaterThan
  -- Commands
  -- Terms
  | TVal
  | TMuTerm
  -- Values
  | TLeft
  | TRight
  | TPair
  | TTriv
--  | TTrue
  | TIn
  | TFun
  | TMinus
  | TPack
--| TFixV
  -- Coterms
  | TEmpty
  | TMuTilda
  | TSplit
  | TCase
  | TApp
  | TUnpack
  | TNot
  | TNeg

%runElab derive "Token" [Show,Eq,Ord]

export
Interpolation Token where
  interpolate (TInt i) = show i
  interpolate (TStr str) = str
  interpolate LParen = "("
  interpolate RParen = ")"
  interpolate TLam = "λ"
  interpolate TTurnstile = ":-"
  interpolate TTurnstileOp = "-:"
  interpolate TColon = ":"
  interpolate TDot = "."
  interpolate TPipe = "|"
  interpolate TComma = ","
  interpolate TCut = "C"
  interpolate TLet = "let"
  interpolate LTEqual = "="
  interpolate LTIn = "in"
  interpolate TAssign = "=:"
  interpolate TAssignOp = ":="
  interpolate TPlus = "+"
  interpolate TMinus = "-"
  interpolate TTen = "*"
  interpolate TFun = "~>"
  interpolate TMu = "Mu"
  interpolate TMuBar = "Mu~"
  interpolate TExists = "∃"
  interpolate TDash = "-"
  interpolate TSwirl = "~"
  interpolate TLessThan = "<"
  interpolate TGreaterThan = ">"
  interpolate TVal = ?interpolate_missing_case_1
  interpolate TMuTerm = ?interpolate_missing_case_2
  interpolate TLeft = ?interpolate_missing_case_3
  interpolate TRight = ?interpolate_missing_case_4
  interpolate TPair = "*"
  interpolate TTriv = "()"
  interpolate TIn = "In"
  interpolate TPack = ?interpolate_missing_case_8
  interpolate TEmpty = ?interpolate_missing_case_9
  interpolate TMuTilda = ?interpolate_missing_case_10
  interpolate TSplit = "split"
  interpolate TNot = "not"
  interpolate TCase = ?interpolate_missing_case_12
  interpolate TApp = ?interpolate_missing_case_13
  interpolate TUnpack = ?interpolate_missing_case_14
  interpolate TWith = ?interpolate_mississng_case_1
  interpolate TNeg = ?intesrpolate_missing_case_1

export
tokFromChar : Char -> Maybe Token
tokFromChar '('   = Just LParen
tokFromChar ')'   = Just RParen
tokFromChar '|'   = Just TPipe
tokFromChar ':'   = Just TColon
tokFromChar ','   = Just TComma
tokFromChar '.'   = Just TDot
tokFromChar '+'   = Just TPlus
tokFromChar '-'   = Just TMinus
tokFromChar '*'   = Just TTen
tokFromChar '*'   = Just TPair
tokFromChar '∃'   = Just TExists
tokFromChar 'μ'   = Just TMu
tokFromChar 'η'   = Just TMuBar
tokFromChar 'λ'   = Just TLam
tokFromChar '-'   = Just TDash
tokFromChar '='   = Just LTEqual
tokFromChar '¬'   = Just TNot
tokFromChar n     = Nothing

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
tok st c ('=' :: ':' :: xs)
  = tok (st :< bounded TAssign c (addCol 2 c)) (addCol 2 c) xs
tok st c (':' :: '=' :: xs)
  = tok (st :< bounded TAssignOp c (addCol 2 c)) (addCol 2 c) xs
tok st c (':' :: '-' :: xs)
  = tok (st :< bounded TTurnstile c (addCol 2 c)) (addCol 2 c) xs
tok st c ('-' :: ':' :: xs)
  = tok (st :< bounded TTurnstileOp c (addCol 2 c)) (addCol 2 c) xs
tok st c ('.' :: xs) = tok (st :< bounded TDot c (incCol c)) (incCol c) xs
-- Reserved
tok st c ('i' :: 'n' :: xs@(x :: _))
  = if isSpace x
       then tok (st :< bounded LTIn c (addCol 2 c)) (addCol 2 c) xs
       else assert_total $ ident st c (addCol 2 c) ['i','n'] xs
tok st c ('l' :: 'e' :: 't' :: xs@(x :: _))
  = if isSpace x
       then tok (st :< bounded TLet c (addCol 3 c)) (addCol 3 c) xs
       else assert_total $ ident st c (addCol 3 c) (unpack "let") xs
tok st c ('w' :: 'i' :: 't' :: 'h' :: xs@(x :: _))
  = if isSpace x
       then tok (st :< bounded TLet c (addCol 4 c)) (addCol 4 c) xs
       else assert_total $ ident st c (addCol 4 c) (unpack "with") xs
-- Values
tok st c ('L' :: 'e' :: 'f' :: 't' :: xs@(x :: _))
  = if isSpace x
       then tok (st :< bounded TLeft c (addCol 4 c)) (addCol 4 c) xs
       else assert_total $ ident st c (addCol 4 c) (unpack "Left") xs

tok st c ('R' :: 'i' :: 'g' :: 'h' :: 't' :: xs@(x :: _))
  = if isSpace x
       then tok (st :< bounded TRight c (addCol 5 c)) (addCol 5 c) xs
       else assert_total $ ident st c (addCol 5 c) (unpack "Right") xs
tok st c ('l' :: 'a' :: 'm' :: xs@(x :: _))
  = if isSpace x
       then tok (st :< bounded TLam c (addCol 3 c)) (addCol 3 c) xs
       else assert_total $ ident st c (addCol 3 c) (unpack "lam") xs
tok st c ('(' :: ')' :: xs)
  = tok (st :< bounded TTriv c (addCol 2 c)) (addCol 2 c) xs
tok st c ('n' :: 'e' :: 'g' :: xs@(x :: _))
  = if isSpace x
       then tok (st :< bounded TNeg c (addCol 3 c)) (addCol 3 c) xs
       else assert_total $ ident st c (addCol 3 c) (unpack "neg") xs
tok st c ('I' :: 'n' :: xs@(x :: _))
  = if isSpace x
       then tok (st :< bounded TIn c (addCol 2 c)) (addCol 2 c) xs
       else assert_total $ ident st c (addCol 2 c) (unpack "In") xs
-- CoTerms
tok st c ('s' :: 'p' :: 'l' :: 'i' :: 't' :: xs@(x :: _))
  = if isSpace x
       then tok (st :< bounded TSplit c (addCol 5 c)) (addCol 5 c) xs
       else assert_total $ ident st c (addCol 5 c) (unpack "split") xs
tok st c ('c' :: 'a' :: 's' :: 'e' :: xs@(x :: _))
  = if isSpace x
       then tok (st :< bounded TCase c (addCol 4 c)) (addCol 4 c) xs
       else assert_total $ ident st c (addCol 4 c) (unpack "case") xs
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
