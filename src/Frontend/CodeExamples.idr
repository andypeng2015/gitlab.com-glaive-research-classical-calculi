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
      (r, l) =: o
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

