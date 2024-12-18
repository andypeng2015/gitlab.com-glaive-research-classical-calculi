module Frontend.Driver

import Data.Pipeline
import Data.List.Quantifiers
import Frontend.Parser
import Frontend.Tokenizer
import Frontend.Lambda
import Text.Bounds
import Text.Parse.Manual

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
                   , LC
                   ]

export
CompilerImpl : PipelineF (Either CompilerError)
                         CompilerPipeline String LC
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
  let c = traceF CompilerImpl line
  printLn c


