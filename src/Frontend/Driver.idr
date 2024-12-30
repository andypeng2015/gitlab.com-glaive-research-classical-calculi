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

CompilerM : Type -> Type
CompilerM = Either CompilerError

runCompiler : ToImplM CompilerM CompilerPipeline
runCompiler input
  = (chars    := Right (unpack input)) |>>>
    (tokens   := mapFst TokenizingPhase (tokenise chars)) |>>>
    (tree     := mapFst ParsingPhase (parseLambda tokens)) |>>>
    (scoped   := mapFst ScopingPhase (scopeCheck tree)) |>>>
    (compiled := mapFst TypecheckingPhase (typecheck scoped)) |>>>
    ()

main : IO ()
main = do
  line <- getLine
  let Right (_ ** _ ** _ ** _ ** cmd ** _)
     = ToRun' CompilerM CompilerPipeline runCompiler line
     | Left err => putStrLn "compiler failed with error: \{show err}"
  putStrLn (show cmd)

{-

parse : String -> String
parse line =
  let showLines = LIST in
  case line of
       Left err => show err
       Right val => "success"

public export
parseTests : String
parseTests = unlines $ map (show . parse) tests
