module Frontend.Driver

import Data.String
import Data.DPipeline
import Data.List.Quantifiers
import Text.Bounds
import Text.Parse.Manual

import Frontend.Tokenizer
import ExpSubst.Polymorphic.Polar.Pipeline.Parser.Parser
import ExpSubst.Polymorphic.Polar.Pipeline.Parser.Ty
--import ExpSubst.Polymorphic.Polar.Pipeline.Parser.Term
import ExpSubst.Polymorphic.Polar.Raw

import ExpSubst.Polymorphic.Polar.Term
--import ExpSubst.Polymorphic.Polar.Pipeline.ScopeCheck 
--import ExpSubst.Polymorphic.Polar.Pipeline.StructureCtx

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
                   ( _ : Sig) .-
--                   ( s : StructSig) .-
--                   ( _ : Cmd s.ctxg s.ctxd) .-
--                   ( _ : Cmd s.ctxg s.ctxd) .-
                   []
[TOKENS] Show (List (Bounded Token)) where
  show x = unwords (map (show . val) x)

CompilerM : Type -> Type
CompilerM = Either CompilerError

public export
runCompiler : ToImplM CompilerM CompilerPipeline
runCompiler input
  = (chars    := Right (unpack input)) |>>>
    (tokens   := mapFst TokenizingPhase   (tokenise chars)) |>>>
    (tree     := mapFst ParsingPhase      (parseLambda tokens)) |>>>
--    (struct   := mapFst StructurePhase    (pure $ toStruct tree )) |>>>
--    (scoped   := mapFst ScopingPhase      (checkCmdStruct struct)) |>>>
--    (normal   := mapFst EvaluationPhase   (stepIter scoped)) |>>>
    -- (compiled := mapFst TypecheckingPhase (typecheck scoped)) |>>>
    ()

public export
parse : String -> String
parse line =
  let ln = TOKENS
      Right (_ ** _ ** tree ** _)
     = ToTrace' CompilerM CompilerPipeline runCompiler line
     | Left err => "compiler failed with error: \{show err}"
  in show tree

