||| How to run the compiler
module Frontend.Compiler

import Data.List1
import Data.String
import Data.List.Quantifiers
import Data.List1.Quantifiers

import Pipeline.Dependent

import Frontend.Tokenizer

import Text.Bounds
import Text.Parse.Manual

import ExpSubst.Polymorphic.Polar.Pipeline.Parser.Parser
import ExpSubst.Polymorphic.Polar.Pipeline.Parser.Ty
import ExpSubst.Polymorphic.Polar.Kind
import ExpSubst.Polymorphic.Polar.Ctx

import ExpSubst.Polymorphic.Polar.Term as Core
import ExpSubst.Polymorphic.Polar.Pipeline.StructureCtx
import ExpSubst.Polymorphic.Polar.Pipeline.ScopeCheck

import ExpSubst.Polymorphic.Polar.Pipeline.Imports

import Ctxs.Triangular

%hide Data.Telescope.Telescope.infixr.(.-)
%hide Ctxs.Ctx1.infixr.(:::)

public export
data CompilerError
  = ParsingPhase String
  | TokenizingPhase (Bounded Err)
  | TypecheckingPhase String
  | ScopingPhase String
  | EvaluationPhase String

export
Show CompilerError where
  show (ParsingPhase str)  = "parsing error: " ++ str
  show (TypecheckingPhase x) = "typechecking error: " ++ show x
  show (TokenizingPhase x) = "tokenizing error: " ++ show x
  show (ScopingPhase x)    = "scoping error: " ++ show x
  show (EvaluationPhase x) = "evaluation error "  ++ show x

-- TODO: typecheck : Term.SigCmd -> Either String (Cmd c.ctxg c.ctxd)

[TOKENS] Show (List (Bounded Token)) where
  show x = unwords (map (show . val) x)

public export
CompilerPipeline : Right.Telescope ?
CompilerPipeline = ( _ : String) .-
                   ( _ : List Char) .-
                   ( _ : List (Bounded Token)) .-
                   ( (c ::: cs) : List1 SigCmd) .-
                   ( (str ::: structs) : All StructSig ((c.name, (mapTyCtx c.ctxg), (mapTyCtx c.ctxd)) ::: mapSigs cs)) .-
                   ( ts : LowerTriangular1 {nms = (c.name, (mapTyCtx c.ctxg), (mapTyCtx c.ctxd)) ::: mapSigs cs}
                                           (MkNCtxs str.kind str.ctxg str.ctxd ::: strToCtxs structs)) .-
                   ( _ : Core.Cmd str.kind str.ctxg str.ctxd) .-
                   ( _ : (k' ** Cmd k' str.ctxg str.ctxd)) .-
                   []

public export
CompilerM : Type -> Type
CompilerM = Either CompilerError

partial public export
RunCompiler : ToImplM CompilerM CompilerPipeline
RunCompiler input
  = (chars    := Right (unpack input)) |>>>
    (tokens   := mapFst TokenizingPhase     (tokenise chars)) |>>>
    (t:::tree := mapFst ParsingPhase        (parseLambda tokens)) |>>>
    (str:::structs :=                       (pure $ toStructs1 (t:::tree) )) |>>>
    (scoped   := mapFst ScopingPhase        (checkCmdStructs1 (str:::structs))) |>>>
    (expanded :=                            (pure $ convertTopLevel1 scoped)) |>>>
    (normal   := mapFst EvaluationPhase     (stepIter expanded)) |>>>
    -- (compiled := mapFst TypecheckingPhase (typecheck scoped)) |>>>
    ()

export partial
compilerExec : String -> ?
compilerExec inp = RunDepM CompilerM CompilerPipeline RunCompiler inp

export partial
compilerPrint : String -> String
compilerPrint inp =
    case compilerExec inp of
         Left err => show err
         Right (_ ** _  ** _ ::: _ ** _ ::: _ ** _ ** _ ** val ** _) => show val.snd
