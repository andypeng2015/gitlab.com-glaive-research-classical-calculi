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
import ExpSubst.Polymorphic.Polar.Ctx

import ExpSubst.Polymorphic.Polar.Term as Core
import ExpSubst.Polymorphic.Polar.Pipeline.StructureCtx
import ExpSubst.Polymorphic.Polar.Pipeline.ScopeCheck

import ExpSubst.Polymorphic.Polar.SOAT
import ExpSubst.Polymorphic.Polar.Pipeline.Imports

import Data.List1.Quantifiers
import Ctxs.Triangular

import System

%hide Data.Telescope.Telescope.infixr.(.-)

%hide Ctxs.Ctx1.infixr.(:::)
%default total

public export
data CompilerError
  = ParsingPhase String
  | TokenizingPhase (Bounded Err)
  | TypecheckingPhase String
  | ScopingPhase String
  | StructurePhase String
  | EvaluationPhase String
  | ImportsPhase String

Show CompilerError where
  show (ParsingPhase str) = "parsing error: " ++ str
  show (TypecheckingPhase x) = "typechecking error: " ++ show x
  show (TokenizingPhase x) = "tokenizing error: " ++ show x
  show (ScopingPhase x) = "scoping error: " ++ show x
  show (StructurePhase x) = "structure error "  ++ show x
  show (EvaluationPhase x) = "evaluation error "  ++ show x
  show (ImportsPhase x) = "imports error "  ++ show x

-- TODO: typecheck : Term.SigCmd -> Either String (Cmd c.ctxg c.ctxd)

public export
CompilerPipeline : Right.Telescope ?
CompilerPipeline = ( _ : String) .-
                   ( _ : List Char) .-
                   ( _ : List (Bounded Token)) .-
                   ( (c ::: cs) : List1 SigCmd) .-
                   ( (str ::: structs) : All StructSig ((c.name, (mapTyCtx c.ctxg), (mapTyCtx c.ctxd)) ::: mapSigs cs)) .-
                   ( ts : LowerTriangular1 {nms=((c.name, (mapTyCtx c.ctxg), (mapTyCtx c.ctxd)) ::: mapSigs cs)}
                                         (MkNCtxs str.kind str.ctxg str.ctxd ::: strToCtxs structs) ) .-
                   ( _ : Core.Cmd str.kind str.ctxg str.ctxd) .-
                   ( _ : (k' ** Cmd k' str.ctxg str.ctxd)) .-
                   []

public export
ParserPipeline : Right.Telescope ?
ParserPipeline = ( _ : String) .-
                   ( _ : List Char) .-
                   ( _ : List (Bounded Token)) .-
                   ( (c ::: cs) : List1 SigCmd) .-
                   ( (str ::: structs) : All StructSig ((c.name, (mapTyCtx c.ctxg), (mapTyCtx c.ctxd)) ::: mapSigs cs)) .-
                   ( ts : LowerTriangular1 {nms=((c.name, (mapTyCtx c.ctxg), (mapTyCtx c.ctxd)) ::: mapSigs cs)}
                                         (MkNCtxs str.kind str.ctxg str.ctxd ::: strToCtxs structs) ) .-
                   []


--(Singleton s, Ctx1 ns, Kind, Ctx1 ms)
[TOKENS] Show (List (Bounded Token)) where
  show x = unwords (map (show . val) x)

CompilerM : Type -> Type
CompilerM = Either CompilerError

partial public export
runCompiler : ToImplM CompilerM CompilerPipeline
runCompiler input
  = (chars    := Right (unpack input)) |>>>
    (tokens   := mapFst TokenizingPhase     (tokenise chars)) |>>>
    (t:::tree := mapFst ParsingPhase        (parseLambda tokens)) |>>>
    (str:::structs := mapFst StructurePhase (pure $ toStructs1 (t:::tree) )) |>>>
    (scoped   := mapFst ScopingPhase        (checkCmdStructs1 (str:::structs))) |>>>
    (expanded := mapFst ImportsPhase        (pure $ convertTopLevel1 scoped)) |>>>
    (normal   := mapFst EvaluationPhase     (stepIter expanded)) |>>>
    -- (compiled := mapFst TypecheckingPhase (typecheck scoped)) |>>>
    ()

partial public export
runParser : ToImplM CompilerM ParserPipeline
runParser input
  = (chars    := Right (unpack input)) |>>>
    (tokens   := mapFst TokenizingPhase     (tokenise chars)) |>>>
    (t:::tree := mapFst ParsingPhase        (parseLambda tokens)) |>>>
    (str:::structs := mapFst StructurePhase (pure $ toStructs1 (t:::tree) )) |>>>
    (scoped   := mapFst ScopingPhase        (checkCmdStructs1 (str:::structs))) |>>>
    ()

{-
1 - ToTrace' does not work in `main` anymore
2 - variables get lost somehow - tmpVar marks it
3 - parser uses "|" to separate commands
4 - need a file import thingy
5 - if i use "let" or "in" in names then the parser crashes

-}
partial public export
main : String -> String
main line =
  let ln = TOKENS
      Right (a ** b ** (c ::: cs) ** (str ::: structs ** (_ ** (_ ** ((v) ** _)))) )
     = ToRun' CompilerM CompilerPipeline runCompiler line
     | Left err => "compiler failed with error: \{show err}"
  in show v

partial public export
mainParse : String -> String
mainParse line =
  let ln = TOKENS
      Right (a ** b ** (c ::: cs) ** (str ::: structs ** (scoped ** ())))
     = ToRun' CompilerM ParserPipeline runParser line
     | Left err => "compiler failed with error: \{show err}"
  in show scoped