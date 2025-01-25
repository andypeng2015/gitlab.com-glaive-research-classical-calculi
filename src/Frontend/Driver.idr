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
import ExpSubst.Polymorphic.Polar.Ty
import ExpSubst.Polymorphic.Polar.Kind

import ExpSubst.Polymorphic.Polar.Term
import ExpSubst.Polymorphic.Polar.Pipeline.StructureCtx
import ExpSubst.Polymorphic.Polar.Pipeline.ScopeCheck 

import System

%hide Data.Telescope.Telescope.infixr.(.-)

%default total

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
                   ( _ : Cmd s.kind s.ctxg s.ctxd) .-
                   ( _ : (k' ** Cmd k' s.ctxg s.ctxd)) .-
                   []
[TOKENS] Show (List (Bounded Token)) where
  show x = unwords (map (show . val) x)

CompilerM : Type -> Type
CompilerM = Either CompilerError

partial public export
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

partial public export
main : String -> String
main line =
  let ln = TOKENS
      Right (_ ** _ ** _ ** _ ** _ )
     = ToTrace' CompilerM CompilerPipeline runCompiler line
     | Left err => "compiler failed with error: \{show err}"
  in ""

