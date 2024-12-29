module Frontend.Driver

import Data.String
import Data.DPipeline
import Data.List.Quantifiers
import Text.Bounds
import Text.Parse.Manual

import Frontend.Tokenizer
import ExpSubst.Polymorphic.CBV.Pipeline.Parser.Parser
import ExpSubst.Polymorphic.CBV.Pipeline.Parser.Ty
import ExpSubst.Polymorphic.CBV.Raw
import ExpSubst.Polymorphic.CBV.Term
import ExpSubst.Polymorphic.CBV.Pipeline.Parser.Tests
import ExpSubst.Polymorphic.CBV.Pipeline.Parser.Term

import System

%hide Data.Telescope.Telescope.infixr.(.-)

public export
data CompilerError
  = ParsingPhase String
  | TokenizingPhase (Bounded Err)
  | TypecheckingPhase String
  | ScopingPhase String

Show CompilerError where
  show (ParsingPhase str) = "parsing error: " ++ str
  show (TypecheckingPhase x) = "typechecking error: " ++ show x
  show (TokenizingPhase x) = "tokenizing error: " ++ show x
  show (ScopingPhase x) = "scoping error: " ++ show x


private infixr 1 `And`
private infixr 1 `AndC`

scopeCheck : Sig -> Either String Term.SigCmd

typecheck : Term.SigCmd -> Either String (Cmd c.ctxg c.ctxd)

public export
CompilerPipeline : Right.Telescope ?
CompilerPipeline = ( _ : String) .-
                   ( _ : List Char) .-
                   ( _ : List (Bounded Token)) .-
                   ( _ : Sig) .-
                   ( c : Term.SigCmd) .-
                   ( _ : Cmd c.ctxg c.ctxd) .-
                   []

test : ToImplM (Either CompilerError) CompilerPipeline
test input = (chars := Right (unpack input))
        |>>> (tokens := mapFst TokenizingPhase (tokenise chars))
        |>>> (tree := mapFst ParsingPhase (parseLambda tokens))
        |>>> (scoped := mapFst ScopingPhase (scopeCheck tree))
        |>>> (compiled := ?aaa)
        |>>> ()

{-

export
CompilerImpl : DPipelineF (Either CompilerError)
                           CompilerPipeline
CompilerImpl =
    ((End (Right . unpack))
    `AndC`
    (\(_ ** (y ** _)) => mapFst TokenizingPhase (tokenise y)))
    `AndC`
    (\(_ ** _ ** bv ** _) => mapFst ParsingPhase (parseLambda bv))
--     `And`
--     (\(_ ** _ ** _ ** tree ** _) => mapFst ScopingPhase (scopeCheck tree))){f = const SigCmd}

{-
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
  case traceF CompilerImpl line of
       Left err => show err
       Right val => "success"

public export
parseTests : String
parseTests = unlines $ map (show . parse) tests
