module ExpSubst.Polymorphic.CBV.Pipeline.Parser.Tests

import ExpSubst.Polymorphic.CBV.Pipeline.Parser.Ty

{-
TODO: 
- make brackets optional in type signature 
- trailing space after brackets
- interchangeable Exists and ∃
- add brackets for disambiguation
-}

public export
tests : List String 
tests = 
  [ "(b : 1 + 1 ) :- (b : 1 + 1 )"
  , "(m : Nat ), (n : Nat ) :- (l : Nat )"
  , "m : Nat, n : Nat :- l : Nat"
  , "(p : Nat * Nat ) :- (l : Nat )"  
  , "(list : Fix a . 1 + a * x ) :- (b : Bool )"
  , "(∃ a . a ~> Bool) :- (b : Bool )"
  , "(∃ a . (a ~> Bool) * Bool ) :- (b : Bool )"
  , "(pack : ∃ a . a ~> Bool ) :- (x : 0 )"
  ]
