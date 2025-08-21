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
import Stellar.API.Continuation.Effect.Maybe
import Stellar.API.Continuation.Effect.System

import Data.String.Parser

%hide Ctxs.Ctx1.infixr.(:::)
%default total

data DriverMessages
  = RunSimple
  | RunREPL
  | RunDebug

noParse : Parser ()
noParse = pure ()

-- The repl has three commands, build a file normall, build a file in debug mode, or run the REPL
covering
commands : Commands
commands =
  toCmd (MkFlagCommand @{noParse} () Void (MkFlag "repl") "Run the REPL") :::
  [ toCmd $ MkFlagCommand @{parseString} String String (MkFlag "build") "Expect a string inline and returns its evaluation"
  , toCmd $ MkFlagCommand @{parseString} String String (MkFlag "debug") "Expect a string inline and returns its evaluation, also print the output of each compiler phase"
  ]

StringAPI : API
StringAPI = Through String

-- The Driver's API is one of:
-- - Running the REPL forever
-- - Running the compiler by providing a file name and obtaining the output
-- - Runnnig the copmiler by providing an expression inline and obtaining the output
DriverAPI : API
DriverAPI = Forever  -- Running the REPL forever
          + (StringAPI  -- Running the compiler with a file
          + StringAPI)  -- Running the compiler with an expression

-- The command-line interface reads flags and converts them into one of the messages the driver expects
covering
cmdParser : CLI =&> All.Maybe DriverAPI
cmdParser = genCLI' commands

-- Run the compiler using the input string as an expression and print the result as a string
partial
compilerCostate : Morphism.Costate StringAPI
compilerCostate = costate compilerPrint

-- Read input commands from the command line and print them out continuously
partial
replCostate : Effect.Costate IO IO Forever
replCostate = Effect.forever' {m = IO} (readLinePrint `compose` pure compilerCostate)

-- Read the input string as
partial
readFileForCompiler : Effect.Costate IO IO StringAPI
readFileForCompiler = readFile `compose` handleError
  where
  printFSError : FileError -> String
  printFSError err = "filesystem error: \{show err}"

  -- Print the errors in STDOut and end the process
  handleError : FSError + StringAPI -[IO]> End
  handleError = Effect.choice {c1 = FSError, c3 = StringAPI, c2 = End, c4 = End}
                    (exitMessage printFSError) (pure compilerCostate) `compose` dia

-- run the driver using the previouly defined runners, one for each endpoint
partial
driverCostate : Effect.Costate IO IO DriverAPI
driverCostate = choice {c1 = () :- Void, c2 = End, c4 = End, c3 = StringAPI + StringAPI}
                       replCostate
                       (choice {c1 = StringAPI, c2 = End, c4 = End, c3 = StringAPI} readFileForCompiler (pure compilerCostate) `compose` dia)
                    `compose` dia

handleParseError : End -[IO]> End
handleParseError = costate1 (const (putStrLn "Could not parse command"))

partial
compilerFrontend : CLI -[IO]> End
compilerFrontend = pure cmdParser `compose` Maybe.All.maybe {a = End, b = DriverAPI} handleParseError driverCostate

partial
main : IO ()
main = Effect.cli {io = IO} compilerFrontend
