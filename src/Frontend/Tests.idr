module Frontend.Tests

import Frontend.Driver
import Data.String

{-
TODO:
- make brackets optional in type signature
- trailing space after brackets
- interchangeable Exists and ∃
- add brackets for disambiguation
-}

Raw : Type
Raw = String

idTest : Raw
idTest = """
id : (i : x) :- (o : x)
  i =: o
"""

letId : Raw
letId = """
  id : :- (o : x)
    let (i : 1) = () in (i =: o)
  """

leftInj : Raw
leftInj = """
  leftInj : (i : a) :- (o : a + b)
    Left i =: o
  """
empty : Raw
empty = """
  empty : :-
  """

empty' : Raw
empty' = """
  empty : -:

  """

oneZero : Raw
oneZero = """
  f : :-
  """

id : Raw
id = """
  id : (i : x) :- (o : b)
    i =: o
  """

letId : Raw
letId = """
  id : :- (o : x)
    let (i : 1) = () in (i =: o)
  """

letImport : Raw
letImport = """

  id : (i : x) :- (o : b)
    i =: o

  |

  letId : :- (o : x)
    let (i : 1) = () in (id)

  """

idOp : Raw
idOp = """
  id : (o : x) -: (i : y)
    o := i
  """

letIdOp : Raw
letIdOp = """
  id : -: (i : x)
    let (o : 1) = neg () in (o := i)
  """

letIdOp' : Raw
letIdOp' = """
  id : (o : T) -: (i : x)
    let (o : T) = T in (o := i)
  """

withId : Raw
withId = """
  id : (o : x) -:
    o := i
    with
      (i : 1) = ()
  """

ps : Raw
ps = """
  id : (i : x), (a : y) :- (o : (x * o * n))
  """

fst : Raw
fst = """
  fst : (o : a) -: (i : (a & b))
    Fst := i
  """

introPair : Raw
introPair = """
iPair : (x : a), (y : b) :- (o : (a * b))
  (x * y) =: o
"""

outPar : Raw
outPar = """
oPar : (x : a), (y : b) -: (o : (a | b))
  (x | y) := o
"""

leftInj : Raw
leftInj = """
leftInj : (i : a) :- (o : a + b)
  Left i =: o
"""

rightInj : Raw
rightInj = """
rightInj : (i : a) :- (o : a + b)
  Right i =: o
"""

introPair : Raw
introPair = """
introPair : (x : a), (y : b) :- (o : a * b)
  (x * y) =: o
"""

delete : Raw
delete = """
delete : (a : t) :- (u : 1)
  () =: u
"""

copy : Raw
copy = """
copy : (v : a) :- (o : a * a)
  (a * a) =: o
"""

-- TODO: (arg . out) needs brackets to disambiguate, how to fix?
apply : Raw
apply = """
apply : (f : a ~> b), (arg : a) :- (out : b)
  f =: (arg . out)
"""

-- TODO: remove necessary parens over (r * l)
-- TODO: needs space left-of `,`
-- TODO: Can we use * in the name of swapTen
swapTen : Raw
swapTen = """
  swapTen : (x : a * b) :- (o : b * a)
    x =: split
      (l : a , r : b)
        (r * l) =: o
  """
swapTen : (x : (a * b)) :- (o : (b * a))
  x =: split
    (l : a , r : b)
      (r * l) =: o
"""

-- TODO: needs identifiers, we want to use swapTen rather than copy-paste it
letTen : Raw
letTen = """
  swapTen : (x : a * b) :- (o : b * a)
    x =: split
      (l : a , r : b)
        (r * l) =: o

  testTen : :- (o : 1 * (1 + 1))
    def swapTen : (x : a * b) :- (o : b * a) in
    let (x : (1 + 1) * 1) = (Left () * ()) in
        swapTen
  """

fst : Raw
fst = """
  fst : (i : a * b) :- (o : a)
    i =: split
      (l : a , r : b)
        l =: o

  snd : (i : a * b) :- (o : a)
    i =: split
      (l : a , r : b)
        r =: o
  """

snd : Raw
snd = """
  """
testTen : :- (o : x)
  let (x : (1 + 1) * 1) = (Left () * ()) in
    (x =: split
      (l : (1 + 1) , r : 1)
        (r * l) =: o)
"""

fstTen : Raw
fstTen = """
fst : (i : a * b) :- (o : a)
  i =: split
    (l : a , r : b)
      l =: o
"""

snd : Raw
snd = """
snd : (i : a * b) :- (o : a)
  i =: split
    (l : a , r : b)
      r =: o
"""

-- TODO: "CoVariable taht not found" - why does it reverse the name of `that`?
sumOut : Raw
sumOut = """
sumOut : (s : a + b) :- (this : a), (that : b)
  s =: case
    (l : a)
      l =: this
    (r : b)
      r =: that
"""

swapSum : Raw
swapSum = """
swapSum : (sum : a + b) :- (o : b + a)
  sum =: case
    (l : a)
      Right l =: o
    (r : b)
      Left r =: o
"""

-- | TODO: test below

-- TODO: needs named constructors
not : Raw
not = """
not : (i : 1 + 1) :- (i : 1 + 1)
  i =: case
    (false : 1)
      Right () =: i
    (true : 1)
      Left () =: i
"""
-- TODO: (a, b : 1 + 1)
and : Raw
and = """
and : (a : 1 + 1), (b : 1 + 1) :- (o : 1 + 1)
  a := case
    (false : 1) =>
      False := o
    (true : 1) =>
      b := case
        (false : 1) =>
          False := o
        (true : 1) =>
          True := o
"""

or : Raw
or = """
or : (a : 1 + 1), (b : 1 + 1) :- (o : 1 + 1)
  a := case
    (false : 1) =>
      b := case
        (false : 1) =>
          False := o
        (true : 1) =>
          True := o
    (true : 1) =>
      True := o
"""

-- TODO: use an existential for Eq
eqBool : Raw
eqBool = """
eqBool : (a : 1 + 1), (b : 1 + 1) :- (o : 1 + 1)
  a := case
    (false : 1) =>
      b := case
        (false : 1) =>
          True := o
        (true : 1) =>
          False := o
    (true : 1) =>
      b := case
        (false : 1) =>
          False := o
        (true : 1) =>
          True := o
"""

ordBool : Raw
ordBool = """
ordBool : (a : 1 + 1), (b : 1 + 1) :- (ord : Ord)

"""

ifte : Raw
ifte = """
ifte : (if : 1 + 1), (then : a), (else : a) :- (out: a)
  if := case
    (false : 1) =>
      then := out
    (true : 1) =>
      else := out
"""

ifte' : Raw
ifte' = """
ifte : (if : Bool), (then : a), (else : b) :- (outa: a), (outb : b)
  if =: case
    (false : 1) =>
      then =: outa
    (true : 1) =>
      else =: outb
"""

maybe : Raw
maybe = """
maybe : (default : b), (f : a ~> b), (m : Maybe a) :- (out : b)
  m =: case
    (nothing : 1) =>
      default =: out
    (just : a)
      f =: app just out
"""

isJust : Raw
isJust = """
isJust : (m : Maybe a) :- (b : 1 + 1)

"""



-- | Nonsense tests for parsing
muCmd : Raw
muCmd = """
muCmd : (i : a) :- (o : a)
  μ (i : x) . (a =: b) =: c
"""

muBarCmd : Raw
muBarCmd = """
muCmd : (i : a) :- (o : a)
  a =: η (i : x) . (a =: b)
"""

packExpr : Raw
packExpr = """
f : (pack : ∃ a . a ~> Bool), (b : a) :- (x : a)
  x =: a
"""

--outl : CoTerm g (Sum a b) d -> CoTerm g a d
--outl e = Mut $ C (Inl $ Var Here) (shiftCoTerm e)

--outr : CoTerm g (Sum a b) d -> CoTerm g b d
--outr e = Mut $ C (Inr $ Var Here) (shiftCoTerm e)

public export
allTests : List String
allTests =
  [ packExpr
--    rightInj
--    leftInj
--    idTest
--  "f : (b : a) :- (b : a)"
--  , "(b : aaa) :- (b : a)"
--  , ":-"
--  , "(m : Nat), (n : Nat) :- (l : Nat)"
--  , "m : Nat, n : Nat :- l : Nat"
--  , "(p : a + a) :- (l : Nat)"
--  , "(list : μ x . a ~> a) :- (b : Bool)"
--  , "(list : ∃ a . a ~> a) :- (b : Bool)"
--  , "(List : ∃ a . (a ~> Bool) * Bool) :- (b : Bool)"
--  , "(pack : ∃ a . a ~> Bool) :- (x : a)"
]

public export
parseTests : String
parseTests = show (mainParse letImport)
