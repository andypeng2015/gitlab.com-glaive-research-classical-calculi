module Frontend.Tests

import ExpSubst.Polymorphic.CBV.Pipeline.Parser.Ty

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

-- TODO: needs identifiers, we want to use swapTen rather than copy-paste it
letTen : Raw 
letTen = """
id : :- (o : x)  
  let (x : (1 + 1) * 1) = (Left () * ()) in 
    (x =: split
      (l : (1 + 1) , r : 1)
        (r * l) =: o)
""" 

fst : Raw 
fst = """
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
      Left l =: o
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
parseTests = unlines $ map (show . parse) allTests
