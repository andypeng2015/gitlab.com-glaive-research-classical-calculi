module Frontend.REPL

import Frontend.Compiler

import Stellar.API
import Stellar.API.Bidirectional.Morphism
import Stellar.API.Continuation.Morphism
import Stellar.API.Continuation.Effect
import Stellar.API.Continuation.Effect.System

public export
data REPLCommand
  = Eval String
  | GetType String


parseCommand : List Char -> REPLCommand
parseCommand (':' :: 't' :: ' ' :: str) = GetType (pack str)
parseCommand (':' :: 't' :: 'y' :: 'p' :: 'e' :: ' ' :: str) = GetType (pack str)
parseCommand str = Eval (pack str)

handleCommand : REPLCommand -> String
handleCommand (Eval str) = compilerPrint str
handleCommand (GetType str) = "get type not supported yet"

REPL : API
REPL = REPLCommand :- String

handleInter : End -[IO]> REPL
handleInter = readLinePrint `compose`
                pure (!! \x => parseCommand (unpack x) ## id)

export
replInteraction : End -[IO]> End
replInteraction = handleInter `compose` pure (costate handleCommand)

