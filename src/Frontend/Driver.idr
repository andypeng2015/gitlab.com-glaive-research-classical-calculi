module Frontend.Driver

import Data.List1
import Data.String
import Data.List.Quantifiers
import Data.List1.Quantifiers
import Data.Maybe.All

import Text.Parse.Manual

import Frontend.REPL
import Frontend.Compiler

import ExpSubst.Polymorphic.Polar.Pipeline.Parser.Parser
import ExpSubst.Polymorphic.Polar.Pipeline.Parser.Ty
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

%hide Ctxs.Ctx1.infixr.(:::)
%default total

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
compilerCostate = costate compilerPrint

partial
readFileForCompiler : Effect.Costate IO IO Str2
readFileForCompiler = readFile `compose` handleError
  where
  printFSError : FileError -> String
  printFSError err = "filesystem error: \{show err}"

  handleError : FSError + Str2 -[IO]> End
  handleError = Effect.choice {c1 = FSError, c3 = Str2, c2 = End, c4 = End}
                    (exitMessage printFSError) (pure compilerCostate) `compose` dia

partial
replCostate : Costate (() :- Void)
replCostate = System.forever replInteraction

driverCostate : Effect.Costate IO IO DriverAPI
driverCostate = choice {c1 = () :- Void, c2 = End, c4 = End, c3 = Str2 + Str2}
                       (pure replCostate)
                       (choice {c1 = Str2, c2 = End, c4 = End, c3 = Str2} ?what ?wue `compose` dia)
                    `compose` dia

compilerFrontend : CLI -[IO]> End
compilerFrontend = pure cmdParser `compose` ?compilerFrontend_rhs

main : IO ()
main = Effect.cli {io = IO} compilerFrontend
