Raw : Type 
Raw = String 

ids : Raw 
ids = """ 
id : (o : x) -: (i : x)  
  o := i
"""

fstTimes : Raw 
fstTimes = """
fstTimes : (o : a) -: (i : a & b) 
  Fst o := i
"""

elimPar : Raw 
elimPar = """ 
  elimPar : (x : a), (y : b) -: (i : a | b)   
    x | y := i
"""


swapPar : Raw 
swapPar = """
swapTen : (o : b | a) -: (i : a | b)
  x := par
    (l : a, r : b) 
      (r * l) =: i
"""

-- | Broken 
swapTimes : Raw 
swapTimes = """
swapTimes : (x : a & b) :- (o : b & a)
  (cocase (l : a, r : b) 
    l =: Snd l 
    r =: Fst r) 
      =: o
"""

--  C (MatPar 
--      (C (Var Here) 
--      (CoVal $ Para (CoVar $ There Here) (CoVar $ Here)))) 
--    (CoVal $ CoVar Here)

