Raw : Type 
Raw = String 

ids : Raw 
ids = """ 
id : (i : x) :- (o : x)  
  i =: o 
"""

swapTen : Raw 
swapTen = """
swapTen : (x : a * b) :- (o : b * a)
  x =: split
    (l : a, r : b) 
      (r * l) =: o
"""

introPair : Raw 
introPair = """ 
  introPair : (x : a), (y : b) :- (o : a * b)  
  x * y =: o 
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

leftSum : Raw 
leftSum = """
leftSum : (i : a) :- (o : a + b)
  Left i := o 
"""

rightSum : Raw 
rightSum = """
rightSum : (i : a) :- (o : a + b)
  Right i := o 
"""

fst : Raw 
fst = """
fst : (i : a * b) :- (o : a)
  i =: split (l : a) (r : b)
    l =: o
"""

snd : Raw 
snd = """
snd : (i : a * b) :- (o : a)
  i =: split (l : a) (r : b)
    r =: o
"""

sumOut : Raw 
sumOut = """
sumOut : (s : a + b) := (o1 : a), (o2 : b)
  s =: case 
    (l : a) =>
      l =: o1
    (r : b) =>
      r =: o2
"""

delete : Raw 
delete = """
delete : (a : t) := (u : 1)
  Triv =: u
"""

apply : Raw 
apply = """
apply : (f : a ~> b), (arg : a) := (out : b)
  f =: app arg out
"""

copy : Raw 
copy = """
copy : (v : a) := (o : a * a)
  (a * a) =: o 
"""

nat3 : Raw 
nat3 = """
"""

