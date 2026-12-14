import CODE.Command
/-!
# The loop and its tools

`Tools` is the complete list of what the engine can do to the outside world.
`serve` is handed one such list and uses nothing else: it has no other way to
reach a file, the screen, the network or another program. `main` is the only
place where the real tools are plugged in.
-/

/-- The engine's permission list. -/
structure Tools (m : Type → Type) where
  /-- Send one command to the window toolkit and return its reply. -/
  window : Array String → m Answer
  realPath : String → m Answer
  fileKind : String → m Answer
  fileSize : String → m Answer
  readFile : String → m Answer
  /-- Replace a file with new contents, all at once. -/
  writeFile : String → ByteArray → m Answer
  /-- Convert another program's file contents into a workbook. -/
  decodeForeign : String → ByteArray → m Answer
  /-- Convert a workbook into another program's file contents. -/
  encodeForeign : String → Phase2.Book → Nat → Bool → m Answer
  createdHere : String → m Answer
  pdf : String → m Answer
  /-- Read the remembered window size. -/
  recallWindowSize : m Answer
  /-- Store the window size, and nothing but a window size. -/
  rememberWindowSize : String → m Answer

/-- Carry out one effect with the matching tool, and with nothing else. -/
def perform {m : Type → Type} (tools : Tools m) : Effect → m Answer
  | .window command => tools.window command
  | .realPath path => tools.realPath path
  | .fileKind path => tools.fileKind path
  | .fileSize path => tools.fileSize path
  | .readFile path => tools.readFile path
  | .writeFile path contents => tools.writeFile path contents
  | .decodeForeign extension contents => tools.decodeForeign extension contents
  | .encodeForeign extension book active created => tools.encodeForeign extension book active created
  | .createdHere path => tools.createdHere path
  | .pdf description => tools.pdf description
  | .recallWindowSize => tools.recallWindowSize
  | .rememberWindowSize size => tools.rememberWindowSize size

/-- Carry out a step's actions in order. The result is the request to send
back to the engine, if any: the answer to a question, or the news that an
instruction could not be carried out. -/
def performAll {m : Type → Type} [Monad m] (tools : Tools m) : List Action → m (Option Request)
  | [] => pure none
  | .tell effect :: rest => do
    match ← perform tools effect with
    | .failed message => pure (some (.failed message))
    | _ => performAll tools rest
  | .ask effect :: _ => do
    return some (.answer (← perform tools effect))

/-- Serve one request: let the engine decide (`step`), carry out what it
decided, and hand any answer straight back, until nothing more is asked.
`rounds` bounds the number of questions one request may lead to. -/
def serve {m : Type → Type} [Monad m] (tools : Tools m) : Nat → State → Request → m State
  | 0, state, _ => pure {state with pending := none}
  | rounds+1, state, request => do
    let (next, actions) := step state request
    match request, ← performAll tools actions.toList with
    | _, none => pure next
    -- Reporting a failure failed as well: stop instead of reporting again.
    | .failed _, some (.failed _) => pure next
    | _, some followUp => serve tools rounds next followUp
