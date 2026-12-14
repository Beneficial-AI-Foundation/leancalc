import CODE.State
/-!
# The engine's way of working

Every function that carries out part of a command is written in `Engine`. An
`Engine` computation is an ordinary calculation: it is given the state and the
answers received so far, and it returns a new state together with the effects
it wants carried out. It cannot read a file, draw on the screen or reach
anything else, because it is handed nothing that can.

When a computation needs an answer from outside (the text in a dialog, the
contents of a file) it calls `ask`. If the answer has already arrived it is
used. If not, the computation stops and reports the question; the loop
carries the question out and the command is run again from the same state
with the answer added. Because a computation is an ordinary calculation, the
second run takes the same path as the first, up to where the new answer is
used.
-/

/-- One run of a command: the state, the answers received so far, how many of
them have been used, and the effects requested since the last answer was used. -/
structure Turn where
  state : State
  answers : Array Answer := #[]
  used : Nat := 0
  told : Array Effect := #[]

/-- Why a run ended early. -/
inductive Halt where
  /-- The command cannot be carried out. The state is left as it was. -/
  | error (message : String)
  /-- An answer is needed. `told` are the effects requested before the question. -/
  | need (told : Array Effect) (question : Effect)

abbrev Engine := StateT Turn (Except Halt)

namespace Engine

/-- Refuse the command with a message. -/
def fail {α : Type} (message : String) : Engine α := fun _ => .error (.error message)

instance : MonadExceptOf String Engine where
  throw message := fail message
  tryCatch body handler := fun turn =>
    match body turn with
    | .error (.error message) => handler message turn
    | other => other

/-- Request an effect whose answer is not needed. -/
def tell (effect : Effect) : Engine Unit :=
  modify fun turn => if turn.used < turn.answers.size then turn else {turn with told := turn.told.push effect}

/-- Request an effect and wait for its answer. -/
def ask (effect : Effect) : Engine Answer := fun turn =>
  match turn.answers[turn.used]? with
  | some answer => .ok (answer, {turn with used := turn.used+1, told := #[]})
  | none => .error (.need turn.told effect)

end Engine
open Engine

/-- One part of the state, with the way to read it and to replace it. -/
structure Field (α : Type) where
  read : State → α
  write : α → State → State

namespace Field
def get {α : Type} (field : Field α) : Engine α := fun turn => .ok (field.read turn.state, turn)
def set {α : Type} (field : Field α) (value : α) : Engine Unit := fun turn =>
  .ok ((), {turn with state := field.write value turn.state})
def modify {α : Type} (field : Field α) (change : α → α) : Engine Unit := fun turn =>
  .ok ((), {turn with state := field.write (change (field.read turn.state)) turn.state})
end Field

def model : Field Phase2.Model := ⟨(·.workbook), fun v s => {s with workbook := v}⟩
def selected : Field Nat := ⟨(·.selection.cell), fun v s => {s with selection := {s.selection with cell := v}}⟩
def selectionAnchor : Field (Option Nat) := ⟨(·.selection.anchor), fun v s => {s with selection := {s.selection with anchor := v}}⟩
def tabRun : Field (Option TabRun) := ⟨(·.selection.tabRun), fun v s => {s with selection := {s.selection with tabRun := v}}⟩
def editHome : Field (Option (Nat × Nat)) := ⟨(·.selection.editHome), fun v s => {s with selection := {s.selection with editHome := v}}⟩
def formulaPick : Field (Option FormulaPick) := ⟨(·.selection.pick), fun v s => {s with selection := {s.selection with pick := v}}⟩
def filePath : Field String := ⟨(·.file.path), fun v s => {s with file := {s.file with path := v}}⟩
def original : Field (Option ByteArray) := ⟨(·.file.original), fun v s => {s with file := {s.file with original := v}}⟩
def saved : Field Phase2.Book := ⟨(·.file.saved), fun v s => {s with file := {s.file with saved := v}}⟩
def csvDelimiter : Field Char := ⟨(·.file.csvDelimiter), fun v s => {s with file := {s.file with csvDelimiter := v}}⟩
def cellClipboard : Field (Option CellClipboard) := ⟨(·.clipboard), fun v s => {s with clipboard := v}⟩
def findText : Field String := ⟨(·.search.findText), fun v s => {s with search := {s.search with findText := v}}⟩
def filterText : Field String := ⟨(·.search.filterText), fun v s => {s with search := {s.search with filterText := v}}⟩
def filterColumn : Field Nat := ⟨(·.search.filterColumn), fun v s => {s with search := {s.search with filterColumn := v}}⟩
def filteredSheet : Field Nat := ⟨(·.search.filteredSheet), fun v s => {s with search := {s.search with filteredSheet := v}}⟩
def calculationCache : Field Incremental.Cache := ⟨(·.results), fun v s => {s with results := v}⟩
def renderedSheet : Field (Phase2.Snapshot × Sheet) := ⟨(·.screen.rendered), fun v s => {s with screen := {s.screen with rendered := v}}⟩
def paintedSelection : Field (List Nat) := ⟨(·.screen.selection), fun v s => {s with screen := {s.screen with selection := v}}⟩
def paintedFormulaRange : Field (List Nat) := ⟨(·.screen.formulaRange), fun v s => {s with screen := {s.screen with formulaRange := v}}⟩
def paintedStyles : Field (Option (Array Phase2.CellStyle × Array Phase2.ColumnStyle)) := ⟨(·.screen.styles), fun v s => {s with screen := {s.screen with styles := v}}⟩
def paintedConditions : Field (List (Nat × String)) := ⟨(·.screen.conditions), fun v s => {s with screen := {s.screen with conditions := v}}⟩
def gridRows : Field Nat := ⟨(·.screen.gridRows), fun v s => {s with screen := {s.screen with gridRows := v}}⟩
def defaultSize : Field Int := ⟨(·.screen.defaultSize), fun v s => {s with screen := {s.screen with defaultSize := v}}⟩
def defaultFamily : Field String := ⟨(·.screen.defaultFamily), fun v s => {s with screen := {s.screen with defaultFamily := v}}⟩
def filterPainted : Field Bool := ⟨(·.screen.filterPainted), fun v s => {s with screen := {s.screen with filterPainted := v}}⟩

/-- Turn a failed calculation into a refused command. -/
def unwrap {α : Type} (v : Except String α) : Engine α :=
  match v with | .ok a => pure a | .error e => fail e

/-- An answer that must be text. -/
def Answer.asText : Answer → Engine String
  | .text value => pure value
  | .failed message => fail message
  | _ => fail "Unexpected answer from the window."

/-- Send the window toolkit one command and wait for its reply. -/
def tk (args : Array String) : Engine String := do (← ask (.window args)).asText
/-- Send the window toolkit one command; no reply is needed. -/
def cmd (args : Array String) : Engine Unit := tell (.window args)
/-- Send the window toolkit a script; no reply is needed. -/
def script (s : String) : Engine Unit := tell (.window #["eval", s])

/-- Write one word so that the window toolkit reads it back as exactly that
word, both in a list and in a command. -/
def tclWord (word : String) : String :=
  if word.isEmpty then "{}"
  else if word.toList.all (fun c => c.isAlphanum || "_.:/+-,=@%^!~".toList.contains c) then word
  else
    let balanced := Id.run do
      let mut depth : Int := 0
      for c in word.toList do
        if c == '{' then depth := depth+1
        if c == '}' then
          depth := depth-1
          if depth < 0 then return false
      return depth == 0
    if balanced && !word.toList.contains '\\' then "{" ++ word ++ "}"
    else String.join (word.toList.map fun c =>
      if c == '\n' then "\\n" else if c == '\r' then "\\r" else if c == '\t' then "\\t"
      else if c.isAlphanum || c.toNat > 127 then String.singleton c
      else "\\" ++ String.singleton c)

/-- A list in the window toolkit's notation. -/
def tclList (words : Array String) : String := String.intercalate " " (words.toList.map tclWord)

/-- Call a window procedure only if the window defines it. -/
def cmdIfDefined (args : Array String) : Engine Unit :=
  cmd #["if", "[info commands " ++ tclWord (args[0]?.getD "") ++ "] ne {}", tclList args]

def realPath (path : String) : Engine String := do (← ask (.realPath path)).asText
def fileKind (path : String) : Engine String := do (← ask (.fileKind path)).asText
def fileSize (path : String) : Engine Nat := do return (← (← ask (.fileSize path)).asText).toNat?.getD 0

/-- The contents of a file, or `none` if there is no such file. -/
def readOptional (path : String) : Engine (Option ByteArray) := do
  match ← ask (.readFile path) with
  | .bytes value => pure (some value)
  | .missing => pure none
  | .failed message => fail message
  | _ => fail "Unexpected answer while reading a file."

def readBinFile (path : String) : Engine ByteArray := do
  match ← readOptional path with
  | some bytes => pure bytes
  | none => fail ("No such file: " ++ path)

/-- Replace a file with these contents. The command is refused if that fails. -/
def atomicWrite (path : String) (bytes : ByteArray) : Engine Unit := do
  match ← ask (.writeFile path bytes) with
  | .failed message => fail message
  | _ => pure ()
