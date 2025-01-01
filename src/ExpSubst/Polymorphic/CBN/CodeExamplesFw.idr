Raw : Type 
Raw = String 

-- Normal syntax 
-- context is -ve term :- -ve coterm
-- cut rule is : Cut : TermN g a d -> CotermN g a d -> Cut g d

ids : Raw 
ids = """ 
id : (i : x) -: (o : x)  
  i := o
"""

elimPar : Raw 
elimPar = """ 
  elimPar : (i : a | b) :- (x : a), (y : b)   
    i =: x | y
"""

fstTimes : Raw 
fstTimes = """
fstTimes : (i : a & b) :- (o : a)  
  i := Fst o 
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

swapPar : Raw 
swapPar = """
swapPar : (x : a | b) :- (o : b | a)
  split 
    (l : a | r : b) 
      v := (l | r)
"""

--  C (MatPar 
--      (C (Var Here) 
--      (CoVal $ Para (CoVar $ There Here) (CoVar $ Here)))) 
--    (CoVal $ CoVar Here)

