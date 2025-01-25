module ExpSubst.Polymorphic.Polar.Pipeline.Parser.Common

import Frontend.Tokenizer

import ExpSubst.Polymorphic.Polar.Term
import ExpSubst.Polymorphic.Polar.Ty
import ExpSubst.Polymorphic.Polar.Kind
import ExpSubst.Polymorphic.Polar.Raw as Raw

import Text.Parse.Core
import Text.Parse

public export
kindTok : Eq t => Kind -> t -> t -> Grammar True s t e ()
kindTok Set x y = readHead $ \h => if x == h then Right () else Left (Expected $ Right x)
kindTok Op x y  = readHead $ \h => if y == h then Right () else Left (Expected $ Right y)
