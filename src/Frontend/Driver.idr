module Frontend.Driver

import Data.Pipeline
import Data.List.Quantifiers
import Frontend.Parser
import Frontend.Tokenizer
import Frontend.Lambda
import Text.Bounds
import Text.Parse.Manual
import Polymorphic.CBV.Raw 


import System

public export
data CompilerError
  = ParsingPhase String
  | TokenizingPhase Err
  | TypecheckingPhase String

Show CompilerError where
  show (ParsingPhase str) = "parsing error: " ++ str
  show (TypecheckingPhase x) = "typechecking error: " ++ show x
  show (TokenizingPhase x) = "tokenizing error: " ++ show x

public export
CompilerPipeline : PipelineSig
CompilerPipeline = [ String
                   , List Char
                   , List (Bounded Token)
                   , SigCmd
                   ]

export
CompilerImpl : PipelineF (Either CompilerError)
                         CompilerPipeline String SigCmd
CompilerImpl = pure . unpack
            :: mapFst (TokenizingPhase . val) . tokenise
            :: FnF (mapFst ParsingPhase . parseLambda)

export
[LIST] Show a => Show (List (Bounded a)) where
  show x = show (map val x)

main : IO ()
main = do
  line <- getLine
  -- overwrite the instance used to print lists
  let showLines = LIST
  let c = toEff CompilerImpl line
  printLn c

parse : String -> String 
parse line = 
  let showLines = LIST in
  show $ toEff CompilerImpl line 