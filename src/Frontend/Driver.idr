module Frontend.Driver

import Data.String
import Data.Dependent.Pipeline
import Data.List.Quantifiers
import Text.Bounds
import Text.Parse.Manual

import Frontend.Tokenizer
import ExpSubst.Polymorphic.CBV.Pipeline.Parser.Parser
import ExpSubst.Polymorphic.CBV.Pipeline.Parser.Ty
import ExpSubst.Polymorphic.CBV.Raw

import ExpSubst.Polymorphic.CBV.Term
import ExpSubst.Polymorphic.CBV.Pipeline.Parser.Term
import ExpSubst.Polymorphic.CBV.Pipeline.ScopeCheck
import ExpSubst.Polymorphic.CBV.Pipeline.StructureCtx

import System

%hide Data.Telescope.Telescope.infixr.(.-)

public export
data CompilerError
  = ParsingPhase String
  | TokenizingPhase (Bounded Err)
  | TypecheckingPhase String
  | ScopingPhase String
  | StructurePhase String
  | EvaluationPhase String

Show CompilerError where
  show (ParsingPhase str) = "parsing error: " ++ str
  show (TypecheckingPhase x) = "typechecking error: " ++ show x
  show (TokenizingPhase x) = "tokenizing error: " ++ show x
  show (ScopingPhase x) = "scoping error: " ++ show x
  show (StructurePhase x) = "structure error "  ++ show x
  show (EvaluationPhase x) = "evaluation error "  ++ show x

-- TODO: typecheck : Term.SigCmd -> Either String (Cmd c.ctxg c.ctxd)

public export
CompilerPipeline : Right.Telescope ?
CompilerPipeline = ( _ : String) .-
                   ( _ : List Char) .-
                   ( _ : List (Bounded Token)) .-
                   ( _ : SigCmd) .-
                   ( s : StructSig) .-
                   ( _ : Cmd s.ctxg s.ctxd) .-
                   ( _ : Cmd s.ctxg s.ctxd) .-
                   []

[TOKENS] Show (List (Bounded Token)) where
  show x = unwords (map (show . val) x)

CompilerM : Type -> Type
CompilerM = Either CompilerError

runCompiler : ToImplM CompilerM CompilerPipeline
runCompiler input
  = (chars    := Right (unpack input)) |>>>
    (tokens   := mapFst TokenizingPhase   (tokenise chars)) |>>>
    (tree     := mapFst ParsingPhase      (parseLambda tokens)) |>>>
    (struct   := mapFst StructurePhase    (pure $ toStruct tree )) |>>>
    (scoped   := mapFst ScopingPhase      (checkCmdStruct struct)) |>>>
    (normal   := mapFst EvaluationPhase   (stepIter scoped)) |>>>
    -- (compiled := mapFst TypecheckingPhase (typecheck scoped)) |>>>
    ()

public export
parse : String -> String
parse line =
  let ln = TOKENS
      Right (_ ** _ ** tree ** _)
     = RunTraceDepM CompilerM CompilerPipeline runCompiler line
     | Left err => "compiler failed with error: \{show err}"
  in show tree

covering
main : IO ()
main = do
  [fileName] <- getArgs
    | _ => putStrLn "could not read argument"
  putStrLn fileName
