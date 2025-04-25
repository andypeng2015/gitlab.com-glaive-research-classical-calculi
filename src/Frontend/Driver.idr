module Frontend.Driver

import Data.List1
import Data.String
import Data.List.Quantifiers
import Data.List1.Quantifiers
import Data.Maybe.All

import Text.Bounds
import Text.Parse.Manual
import Pipeline.Dependent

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

import Ctxs.Triangular

import System
import System.File

import Stellar.CLI
import Stellar.API.Maybe
import Stellar.API.Continuation.Effect
import Stellar.API.Continuation.Effect.System

%hide Data.Telescope.Telescope.infixr.(.-)

%hide Ctxs.Ctx1.infixr.(:::)
%default total

public export
data CompilerError
  = ParsingPhase String
  | TokenizingPhase (Bounded Err)
  | TypecheckingPhase String
  | ScopingPhase String
  | EvaluationPhase String

Show CompilerError where
  show (ParsingPhase str)  = "parsing error: " ++ str
  show (TypecheckingPhase x) = "typechecking error: " ++ show x
  show (TokenizingPhase x) = "tokenizing error: " ++ show x
  show (ScopingPhase x)    = "scoping error: " ++ show x
  show (EvaluationPhase x) = "evaluation error "  ++ show x

-- TODO: typecheck : Term.SigCmd -> Either String (Cmd c.ctxg c.ctxd)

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

[TOKENS] Show (List (Bounded Token)) where
  show x = unwords (map (show . val) x)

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

partial
compilerExec : String -> ?
compilerExec inp = RunDepM CompilerM CompilerPipeline RunCompiler inp

data DriverMessages
  = RunSimple
  | RunREPL
  | RunDebug

commands : Commands
commands =
  MkCommand () Void "repl" "Run the repl" :::
  [ MkCommand String String "build" "Expect a string inline and returns its evaluation"
  , MkCommand String String "debug" "Expect a string inline and returns its evaluation, also print the output of each compiler phase"
  ]

Str2 : API
Str2 = Twice String

DriverAPI : API
DriverAPI = (() :- Void) + (Str2 + Str2)

cmdParser : CLI =&> All.Maybe DriverAPI
cmdParser = genCLI' commands

partial
compilerCostate : Morphism.Costate Str2
compilerCostate = costate (\inp =>
    case compilerExec inp of
         Left err => show err
         Right (_ ** _  ** _ ::: _ ** _ ::: _ ** _ ** _ ** val ** _) => show val.snd)

partial
readFileForCompiler : Effect.Costate IO IO Str2
readFileForCompiler = readFile `compose` handleError
  where
  printFSError : FileError -> String
  printFSError err = "filesystem error: \{show err}"

  handleError : FSError + Str2 -[IO]> End
  handleError = Effect.choice {c1 = FSError, c3 = Str2, c2 = End, c4 = End}
                    (exitMessage printFSError) (pure compilerCostate) `compose` dia

replCostate : Costate (() :- Void)
replCostate = ?replCostate_rhs

driverCostate : Effect.Costate IO IO DriverAPI
driverCostate = choice {c1 = () :- Void, c2 = End, c4 = End, c3 = Str2 + Str2}
                       (pure replCostate)
                       (choice {c1 = Str2, c2 = End, c4 = End, c3 = Str2} ?what ?wue `compose` dia)
                    `compose` dia

compilerFrontend : CLI -[IO]> End
compilerFrontend = pure cmdParser `compose` ?compilerFrontend_rhs

main : IO ()
main = Effect.cli {io = IO} compilerFrontend
