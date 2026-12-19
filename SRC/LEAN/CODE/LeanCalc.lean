import CODE.DevicePolicy
import CODE.Phase2Tests
import CODE.AdvancedTests
import CODE.Stage3Tests
import CODE.InterchangeTests
import CODE.FeatureTests
import CODE.Loop
import CODE.Converters
open Lean
/-!
# The input/output shell

This file is the only part of the app, apart from the file converters and the
built-in tests, that touches Lean's real input and output. It plugs the real
tools into the loop, keeps the state between one request and the next, and
passes each request from the window toolkit to `serve`.

The window toolkit owns the event loop: it calls `onEvent` once for each
request and needs the result before that call returns. So the loop is turned
inside out compared with a program that reads requests itself: each call of
`onEvent` is one turn of the loop, and the state is kept in one reference cell
between turns.
-/

@[extern "calc_tk_init"] opaque tkInit (gui : Bool) : IO Unit
@[extern "calc_tk_call"] opaque tkCall (args : @& Array String) : IO String
@[extern "calc_tk_loop"] opaque tkLoop : IO Unit
@[extern "calc_atomic_write"] opaque atomicWriteFile (path : @& String) (data : @& ByteArray) : IO Unit
@[extern "calc_is_main_thread"] opaque isMainThread : IO Bool
@[extern "calc_startup_configured"] opaque startupConfigured : IO Bool

/-- A failed tool reports the failure as its answer; it never stops the loop. -/
def answering (action : IO Answer) : IO Answer := do
  try action catch e => pure (.failed (toString e))

/-- Where the window size is kept. It is set only when the app starts normally; the
built-in tests leave it unset, or point it at a temporary file. -/
initialize windowSizeFile : IO.Ref (Option System.FilePath) ← IO.mkRef none

/-- The per-user settings folder of the system LeanCalc is running on. -/
def windowSizeLocation : IO (Option System.FilePath) := do
  let folder ← if System.Platform.isWindows then pure ((← IO.getEnv "APPDATA").map System.FilePath.mk)
    else if System.Platform.isOSX then pure ((← IO.getEnv "HOME").map (System.FilePath.mk · / "Library" / "Application Support"))
    else match ← IO.getEnv "XDG_CONFIG_HOME" with
      | some folder => pure (some (System.FilePath.mk folder))
      | none => pure ((← IO.getEnv "HOME").map (System.FilePath.mk · / ".config"))
  return folder.map (· / "LeanCalc" / "window-size.txt")

/-- The real tools. This list is everything the engine can do to the outside
world. -/
def realTools : Tools IO where
  window args := answering do pure (.text (← tkCall args))
  realPath path := answering do pure (.text (← IO.FS.realPath path).toString)
  fileKind path := answering do
    let file := System.FilePath.mk path
    if ← file.isDir then pure (.text "directory")
    else if ← file.pathExists then pure (.text "file") else pure (.text "missing")
  fileSize path := answering do pure (.text (toString (← (System.FilePath.mk path).metadata).byteSize))
  readFile path := do
    try pure (.bytes (← IO.FS.readBinFile path))
    catch e => match e with | .noFileOrDirectory .. => pure .missing | _ => pure (.failed (toString e))
  writeFile path contents := answering do atomicWriteFile path contents; pure .done
  decodeForeign extension contents := answering do
    let (book,active) ← Converters.decode extension contents
    pure (.workbook book active)
  encodeForeign extension book active created := answering do
    pure (.bytes (← Converters.encode extension book active created))
  createdHere path := answering do pure (.text (if ← Converters.createdHere path then "1" else "0"))
  pdf description := answering do pure (.bytes (← Converters.pdfBytes description))
  recallWindowSize := do
    match ← windowSizeFile.get with
    | none => pure .missing
    | some file => try pure (.text (((← IO.FS.readFile file).splitOn "\n").headD "")) catch _ => pure .missing
  -- Whatever it is handed, this tool writes only a validated window size, to one fixed file.
  rememberWindowSize size := answering do
    match ← windowSizeFile.get, windowSize size with
    | some file, some size =>
      if let some folder := file.parent then IO.FS.createDirAll folder
      IO.FS.writeFile file (size ++ "\n")
      pure .done
    | _, _ => pure .done

/-- The state between one request and the next. -/
initialize appState : IO.Ref State ← IO.mkRef {}
/-- Whether a request is being served, and the requests that arrived meanwhile. -/
initialize serving : IO.Ref Bool ← IO.mkRef false
initialize waiting : IO.Ref (Array (Array String)) ← IO.mkRef #[]

partial def drain (tools : Tools IO) : IO Unit := do
  let queue ← waiting.get
  if h : 0 < queue.size then
    waiting.set (queue.extract 1 queue.size)
    if let some command := decodeCommand queue[0] then
      appState.set (← serve tools 100000 (← appState.get) (.command command))
    drain tools

/-- Serve one command, then any that the window sent while it was being served. -/
def submit (tools : Tools IO) (command : Option _root_.Command) : IO Unit := do
  serving.set true
  try
    if let some command := command then
      appState.set (← serve tools 100000 (← appState.get) (.command command))
    drain tools
  finally serving.set false

/-- Called by the window toolkit for every request. -/
@[export calc_event] def onEvent (args : Array String) : IO Unit := do
  if ← serving.get then waiting.modify (·.push args)
  else submit realTools (decodeCommand args)

/-! ## Built-in tests

The tests below drive the engine's functions directly. `runEngine` runs one
engine computation against the same state and tools as the app. -/

def tellNow (effect : Effect) : IO Unit := do
  if let .failed message ← perform realTools effect then throw (IO.userError message)

partial def runEngine {α : Type} (computation : Engine α) : IO α := do
  let state ← appState.get
  let rec loop (answers : Array Answer) : IO α := do
    match computation.run {state := state, answers := answers} with
    | .ok (value, turn) =>
      appState.set turn.state
      for effect in turn.told do tellNow effect
      pure value
    | .error (.error message) => throw (IO.userError message)
    | .error (.need told question) =>
      for effect in told do tellNow effect
      loop (answers.push (← perform realTools question))
  loop #[]

instance : MonadLift Engine IO := ⟨runEngine⟩

/-- In tests, the message box that reports a refused command is recorded
instead of shown, so that a test can see that the command was refused. -/
initialize refused : IO.Ref (Option String) ← IO.mkRef none
def testWindow (args : Array String) : IO Answer := do
  if args.size == 7 && args[0]! == "tk_messageBox" && args[2]! == "error" && args[4]! == "LeanCalc" then
    refused.set (some args[6]!)
    pure (.text "ok")
  else realTools.window args
def testTools : Tools IO := {realTools with window := testWindow}

/-- Send the engine a command exactly as the window does: through `step` and
`serve`. A refused command is reported to the test as an error. -/
def dispatch (args : Array String) : IO Unit := do
  refused.set none
  submit testTools (decodeCommand args)
  if let some message ← refused.get then throw (IO.userError message)

instance [BEq ε] [BEq α] : BEq (Except ε α) where
  beq a b := match a, b with
    | .ok x, .ok y => x == y
    | .error x, .error y => x == y
    | _, _ => false
def Except.isError (x : Except ε α) : Bool := match x with | .error _ => true | _ => false

initialize passed : IO.Ref Nat ← IO.mkRef 0
/-- The desktop suite's results file. With a window, the toolkit discards what the app
prints, so that suite also writes each result here and carries on after a failure. -/
initialize resultsFile : IO.Ref (Option System.FilePath) ← IO.mkRef none
initialize failed : IO.Ref Nat ← IO.mkRef 0
def note (line : String) : IO Unit := do
  IO.println line
  if let some file ← resultsFile.get then
    let h ← IO.FS.Handle.mk file .append
    h.putStrLn line
def check (name : String) (ok : Bool) : IO Unit := do
  if !ok then
    if (← resultsFile.get).isNone then throw <| IO.userError ("FAIL: " ++ name)
    failed.modify (·+1)
    note ("FAIL: " ++ name)
  else
    passed.modify (·+1)
    note ("PASS: " ++ name)
def calculate (formula : String) : Except String Rat := value (put emptySheet 0 ("="++formula)) 0
def sample : Sheet := put (put (put (put emptySheet 0 "1") 1 "2") 26 "3") 27 "4"

def selfTests : IO Unit := do
  check "First cell address" (parseAddress "A1" == some 0)
  check "Last cell address" (parseAddress "Z100" == some 2599)
  check "Lowercase addresses" (parseAddress "b2" == some 27)
  check "Whitespace around addresses" (parseAddress " A1 " == some 0)
  check "Reject row zero" ((parseAddress "A0").isNone)
  check "Reject row beyond sheet" ((parseAddress "A101").isNone)
  check "Reject column beyond sheet" ((parseAddress "AA1").isNone)
  check "Reject missing row" ((parseAddress "A").isNone)
  check "Address round-trip across all 2600 cells" ((List.range 2600).all (fun i => parseAddress (address i) == some i))
  check "Empty sheet dimensions and contents" (emptySheet.size == 2600 && emptySheet.all (· == ""))
  check "Parse positive integer" (decimal "42" == some 42)
  check "Parse negative decimal" (decimal "-1.25" == some (mkRat (-5) 4))
  check "Parse leading decimal point" (decimal ".5" == some (mkRat 1 2))
  check "Parse explicit plus" (decimal "+3" == some 3)
  check "Reject multiple decimal points" ((decimal "1.2.3").isNone)
  check "Reject lone decimal point" ((decimal ".").isNone)
  check "Exact decimal addition" (calculate "0.1+0.2" == .ok (mkRat 3 10))
  check "Display terminating decimal" (showNumber (mkRat (-1) 8) == "-0.125")
  check "Display repeating result as fraction" (showNumber (mkRat 1 3) == "1/3")
  check "Preserve Unicode text" (display (put emptySheet 0 "café λ 日本語") 0 == "café λ 日本語")
  check "Formula addition" (calculate "2+3" == .ok 5)
  check "Formula subtraction" (calculate "2-7" == .ok (-5))
  check "Formula multiplication" (calculate "6*7" == .ok 42)
  check "Formula division" (calculate "3/2" == .ok (mkRat 3 2))
  check "Multiplication precedence" (calculate "2+3*4" == .ok 14)
  check "Parentheses precedence" (calculate "(2+3)*4" == .ok 20)
  check "Left-associative subtraction" (calculate "10-3-2" == .ok 5)
  check "Left-associative division" (calculate "12/3/2" == .ok 2)
  check "Unary minus and plus" (calculate "-(-3)+ +2" == .ok 5)
  check "Formula whitespace" (calculate " 2 + 3 " == .ok 5)
  check "Reference another cell" (value (put (put emptySheet 0 "7") 1 "=A1*2") 1 == .ok 14)
  check "Recalculate changed dependency" (value (put (put (put emptySheet 0 "7") 1 "=A1*2") 0 "9") 1 == .ok 18)
  check "Blank references equal zero" (calculate "B1+2" == .ok 2)
  check "Text reference is an error" (value (put (put emptySheet 0 "hello") 1 "=A1+1") 1 == .error "#VALUE!")
  check "Division by zero error" (calculate "1/0" == .error "#DIV/0!")
  check "Direct circular reference" (calculate "A1" == .error "#CYCLE!")
  check "Indirect circular reference" (value (put (put emptySheet 0 "=B1") 1 "=A1") 0 == .error "#CYCLE!")
  check "Out-of-range reference error" (calculate "A101" == .error "#REF!")
  check "Unknown function error" (calculate "AVG(B1:B2)" == .error "#NAME?")
  check "Reject trailing expression tokens" (calculate "2 3" == .error "#PARSE!")
  check "Reject unmatched parentheses" (calculate "(2+3" == .error "#PARSE!")
  check "Rectangular SUM" (value (put sample 2 "=SUM(A1:B2)") 2 == .ok 10)
  check "Reversed SUM endpoints" (value (put sample 2 "=sum(B2:A1)") 2 == .ok 10)
  check "SUM skips text and blank cells" (value (put (put sample 0 "text") 2 "=SUM(A1:B3)") 2 == .ok 9)
  check "SUM propagates formula errors" (value (put (put sample 0 "=1/0") 2 "=SUM(A1:B2)") 2 == .error "#DIV/0!")
  check "Formula length limit" (calculate (String.ofList (List.replicate 513 '1')) == .error "#LIMIT!")
  check "Apostrophe forces literal text" (display (put emptySheet 0 "'=1+2") 0 == "=1+2")
  check "Editing affects only chosen cell" ((put sample 1 "99")[0]! == "1" && (put sample 1 "99")[1]! == "99" && (put sample 1 "99")[26]! == "3")
  check "Out-of-bounds edit is unchanged" (put sample 2600 "bad" == sample)
  check "Undo restores previous sheet" ((undoEdit (edit (singleModel sample) 0 "99")).sheet == sample)
  check "Redo restores undone edit" ((redoEdit (undoEdit (edit (singleModel sample) 0 "99"))).sheet == put sample 0 "99")
  check "New edit clears redo history" ((edit (undoEdit (edit (singleModel sample) 0 "99")) 1 "88").redo.isEmpty)
  check "Identical edit does not create undo history" ((edit (singleModel sample) 0 "1").undo.isEmpty)
  check "File round-trip preserves formulas and Unicode" (decode (encode (put (put sample 2 "=SUM(A1:B2)") 3 "λ\n\"text\"")) == .ok (put (put sample 2 "=SUM(A1:B2)") 3 "λ\n\"text\""))
  check "Reject malformed file" ((decode "not JSON").isError)
  check "Reject unsupported file version" ((decode ((encode sample).replace "LeanCalc-1" "LeanCalc-2")).isError)
  check "Reject incorrect sheet dimensions" ((decode (encode #["one cell"])).isError)
  check "Reject oversized or NUL-containing cells" ((decode (encode (put emptySheet 0 (String.ofList (List.replicate 4097 'x'))))).isError && (decode (encode (put emptySheet 0 "\u0000"))).isError)
  tkInit false
  check "Native main thread and noninteractive startup" ((← isMainThread) && (← startupConfigured))
  let literal := "λ [error injection] {$name}; \"quotes\""
  check "Tcl bridge preserves text without evaluation" ((← tk #["lindex", ← tk #["list", literal], "0"]) == literal)
  let temp ← tk #["file", "tempfile", "calcTestChannel"]
  let path ← tk #["set", "calcTestChannel"]
  cmd #["close", temp]
  try
    let before ← readOptional path
    let bytes ← saveChecked path before sample
    let roundTrip := (← readOptional path) == some bytes
    let rejected ← try
      discard <| saveChecked path before emptySheet
      pure false
      catch _ => pure true
    check "Atomic save round-trip and conflict protection" (roundTrip && rejected && (← readOptional path) == some bytes)
  finally IO.FS.removeFile path
  if (← passed.get) != 61 then throw <| IO.userError "Expected exactly 61 tests."
  IO.println "61/61 tests passed."

-- Headless interaction checks use the real Lean command handlers and Tcl key
-- translation. Widget calls are replaced by small adapters; painting is tested
-- separately by --gui-self-test on a desktop.
def interactionTests : IO Unit := do
  tkInit false
  script cellUIScript
  script "proc focus {args} {if {[llength $args]} {set ::testFocus [lindex $args 0]}; return $::testFocus}; set ::testFocus .grid"
  script "proc noop {args} {}; foreach name {.grid .grid.editor .addr .status calcSyncSheets wm} {interp alias {} $name {} noop}; proc calcRevealCell {} {}; proc calcPlaceEditor {} {}"
  refresh
  dispatch #["select", "1", "2"]
  check "Cell click selects B2 and keeps grid focus" ((← selected.get) == 27 && (← tk #["focus"]) == ".grid")
  cmd #["calcTyped", "7", "0"]
  check "Typing starts an in-cell draft with editor focus" ((← tk #["set", "::calcDraft"]) == "7" && (← tk #["set", "::calcEditing"]) == "1" && (← tk #["focus"]) == ".grid.editor")
  check "Draft is not committed prematurely" ((← model.get).sheet[27]! == "")
  cmd #["append", "::calcDraft", "2"]
  dispatch #["down"]
  check "Enter commits all typed characters and moves down" ((← model.get).sheet[27]! == "72" && (← selected.get) == 53 && (← tk #["focus"]) == ".grid")
  dispatch #["undo"]
  check "Undo reverses the whole in-cell edit" ((← model.get).sheet[27]! == "")
  dispatch #["redo"]
  check "Redo restores the whole in-cell edit" ((← model.get).sheet[27]! == "72")
  dispatch #["select", "1", "2"]
  dispatch #["begin"]
  check "Edit existing keeps the original contents" ((← tk #["set", "::calcDraft"]) == "72" && (← tk #["set", "::calcEditing"]) == "1")
  cmd #["set", "::calcDraft", "99"]
  dispatch #["cancel"]
  check "Escape restores both draft and committed value" ((← tk #["set", "::calcDraft"]) == "72" && (← model.get).sheet[27]! == "72" && (← tk #["set", "::calcEditing"]) == "0")
  dispatch #["type", "=2+3"]
  dispatch #["select", "0", "1"]
  check "Clicking another cell commits and recalculates the edit" ((← selected.get) == 0 && display (← model.get).sheet 27 == "5")
  cmd #["set", "::calcDraft", "=B2*2"]
  dispatch #["apply"]
  check "Formula-bar draft uses the same commit path" (display (← model.get).sheet 0 == "10")
  dispatch #["begin"]
  check "Editing a formula shows its source rather than result" ((← tk #["set", "::calcDraft"]) == "=B2*2")
  dispatch #["cancel"]
  check "Arrow navigation stays inside sheet boundaries" (moveCell 0 "left" == 0 && moveCell 0 "up" == 0 && moveCell 25 "right" == 25 && moveCell 2599 "down" == 2599 && moveCell 27 "left" == 26 && moveCell 27 "up" == 1)
  check "Tab and Shift-Tab cross row boundaries and stop at ends" (moveCell 25 "next" == 26 && moveCell 26 "previous" == 25 && moveCell 0 "previous" == 0 && moveCell 2599 "next" == 2599)
  let literal := "λ [error injected] {$value}; \"quotes\""
  cmd #["calcTyped", literal, "0"]
  check "Typing Unicode and Tcl punctuation is literal data" ((← tk #["set", "::calcDraft"]) == literal)
  cmd #["calcTyped", "x", "4"]
  cmd #["calcTyped", "x", "8"]
  cmd #["calcTyped", "\n", "0"]
  check "Shortcut modifiers and control characters do not replace cells" ((← tk #["set", "::calcDraft"]) == literal)
  dispatch #["cancel"]
  dispatch #["type", String.ofList (List.replicate 4097 'x')]
  let rejected ← try dispatch #["next"]; pure false catch _ => pure true
  check "Invalid draft blocks navigation without losing original data" (rejected && (← selected.get) == 0 && (← model.get).sheet[0]! == "=B2*2")
  dispatch #["cancel"]
  let channel ← tk #["file", "tempfile", "interactionTestPath"]
  let base ← tk #["set", "interactionTestPath"]
  cmd #["close", channel]
  IO.FS.removeFile base
  let path := base ++ ".lcalc"
  try
    filePath.set path
    original.set (← readOptional path)
    dispatch #["type", "123"]
    let success ← saveFile false
    let bytes ← IO.FS.readFile path
    check "Save commits and persists a pending in-cell edit" (success && (Phase2.decodeBook bytes).toOption == some ((← model.get).book,(← model.get).active) && (← model.get).sheet[0]! == "123")
  finally IO.FS.removeFile path
  IO.println s!"{← passed.get} interaction checks passed (headless widget adapters)."

/-- Desktop-suite checks for pasting several lines while a cell is being edited. -/
def guiPasteTests : IO Unit := do
  -- Review feedback MAC-5: pasting several lines while a cell is being edited.
  model.set (singleModel (Sheet.blank 2600)); saved.set (← model.get).book
  selected.set 0; selectionAnchor.set none; refresh
  script "update; clipboard clear; clipboard append \"one\\ntwo\\nthree\"; focus -force .grid; update; event generate .grid <F2>; update"
  let editingBefore ← tk #["set","::calcEditing"]
  script "event generate [focus] <Command-v>; update"
  let filled := (← model.get).sheet
  check "GUI pasting three lines into an empty cell being edited fills three cells downwards"
    (editingBefore == "1" && filled[0]! == "one" && filled[26]! == "two" && filled[52]! == "three" && (← tk #["set","::calcEditing"]) == "0")
  script "set ::pasteAsked {}; set ::pasteAnswer yes; proc tk_messageBox {args} {lappend ::pasteAsked [dict get $args -message]; return $::pasteAnswer}"
  dispatch #["goto","C1"]
  script "update; focus -force .grid; update"
  for key in ["a","b"] do script ("event generate [focus] <KeyPress> -keysym " ++ key ++ "; update")
  script "event generate [focus] <Command-v>; update"
  let asked ← tk #["set","::pasteAsked"]
  let filled := (← model.get).sheet
  script "focus -force .grid; event generate .grid <Command-z>; update"
  let undone := (← model.get).sheet
  check "GUI pasting lines into a cell that has text asks first; Yes fills downwards in one Undo step"
    (asked == "{Paste 3 lines into 3 cells going down?}" && filled[2]! == "one" && filled[28]! == "two" && filled[54]! == "three" &&
     undone[2]! == "" && undone[28]! == "" && undone[54]! == "")
  dispatch #["goto","E1"]
  script "update; focus -force .grid; update; set ::pasteAnswer no; event generate [focus] <KeyPress> -keysym a; update; event generate [focus] <Command-v>; update"
  let kept ← tk #["set","::calcDraft"]
  let stillEditing ← tk #["set","::calcEditing"]
  dispatch #["cancel"]
  check "GUI answering No keeps the pasted text in the one cell being edited"
    (kept.startsWith "aone" && stillEditing == "1" && (← model.get).sheet[30]! == "")
  dispatch #["goto","G1"]
  script "update; focus -force .grid; update; set ::pasteAnswer cancel; event generate [focus] <KeyPress> -keysym a; update; event generate [focus] <Command-v>; update"
  let untouched ← tk #["set","::calcDraft"]
  dispatch #["cancel"]
  check "GUI answering Cancel pastes nothing" (untouched == "a" && (← model.get).sheet[6]! == "" && (← model.get).sheet[32]! == "")
  -- Hands-on finding of 14 December 2026: the editing box is not drawn on a sheet the formula does not belong to.
  model.set {book:=#[{name:="First",cells:=emptySheet},{name:="Second",cells:=emptySheet}]}
  saved.set (← model.get).book
  selected.set 2; selectionAnchor.set none; refresh
  script "update"
  dispatch #["type","=SUM("]
  dispatch #["sheet","1"]
  script "update"
  let onOtherSheet ← tk #["winfo","ismapped",".grid.editor"]
  let nameOnOtherSheet ← tk #[".addr","cget","-text"]
  dispatch #["sheet","0"]
  script "update"
  let backHome ← tk #["winfo","ismapped",".grid.editor"]
  dispatch #["cancel"]
  check "GUI no editing box is drawn on another sheet while a cell is picked there; it returns with the home sheet" (onOtherSheet == "0" && backHome == "1" && nameOnOtherSheet == "C1")

def guiTests : IO Unit := do
  IO.FS.createDirAll "tmp"
  IO.FS.writeFile "tmp/gui-self-test.log" ""
  resultsFile.set (some "tmp/gui-self-test.log")
  tkInit true
  setupUI
  script "set ::testErrors {}; proc bgerror {message} {lappend ::testErrors $message}"
  cmd #["update"]
  script "lassign [.grid bbox 0 A] x y w h; event generate .grid <Button-1> -x [expr {$x+8}] -y [expr {$y+8}]; event generate .grid <ButtonRelease-1> -x [expr {$x+8}] -y [expr {$y+8}]"
  script "focus -force .grid; update"
  cmd #["event", "generate", ".grid", "<KeyPress>", "-keysym", "1"]
  cmd #["event", "generate", ".grid.editor", "<KeyPress>", "-keysym", "2"]
  check "GUI typing in selected cell synchronizes formula bar" ((← tk #[".formula", "get"]) == "12" && (← tk #["focus"]) == ".grid.editor")
  cmd #["event", "generate", ".grid.editor", "<Return>"]
  check "GUI Enter commits and moves to next row" ((← model.get).sheet[0]! == "12" && (← selected.get) == 26)
  cmd #["event", "generate", ".grid", "<F2>"]
  cmd #[".grid.editor", "insert", "end", "=A1*2"]
  check "GUI cell editor and formula bar share formula text" ((← tk #[".formula", "get"]) == "=A1*2")
  cmd #["event", "generate", ".grid.editor", "<Tab>"]
  check "GUI formula recalculation and Tab navigation" ((← tk #[".grid", "set", "1", "A"]) == "24" && (← selected.get) == 27)
  cmd #["event", "generate", ".grid", "<Left>"]
  cmd #["event", "generate", ".grid", "<F2>"]
  check "GUI F2 edits raw formula" ((← tk #[".grid.editor", "get"]) == "=A1*2")
  cmd #[".grid.editor", "insert", "end", "+100"]
  cmd #["event", "generate", ".grid.editor", "<Escape>"]
  check "GUI Escape cancels uncommitted changes" ((← model.get).sheet[26]! == "=A1*2" && (← tk #[".formula", "get"]) == "=A1*2")
  dispatch #["undo"]
  check "GUI undo restores previous cell contents" ((← model.get).sheet[26]! == "")
  dispatch #["redo"]
  check "GUI redo restores in-cell formula" ((← model.get).sheet[26]! == "=A1*2")
  dispatch #["select", "99", "26"]
  cmd #["update"]
  check "GUI navigation reveals far-right bottom cell" ((← tk #["winfo", "ismapped", ".grid.editor"]) == "1")
  -- Review feedback of 14 December 2026, MAC-4 and MAC-2.
  script "set ::opened 0; set ::openedAs [wm geometry .]; catch {regexp {^([0-9]+)x([0-9]+)\\+(-?[0-9]+)\\+(-?[0-9]+)$} $::openedAs -> w h x y; set ::opened [expr {$w >= 1000 && $h >= 600 && $x >= 0 && $y >= 0 && $x+$w <= [winfo screenwidth .] && $y+$h <= [winfo screenheight .]}]}"
  note ("NOTE first window: " ++ (← tk #["set","::openedAs"]) ++ " on a main display of " ++ (← tk #["winfo","screenwidth","."]) ++ "x" ++ (← tk #["winfo","screenheight","."]))
  check "GUI first window opens at a usable size, wholly on the main display" ((← tk #["set","::opened"]) == "1")
  script "rename calcChoose calcChooseShipped; proc calcChoose {message detail default cancel args} {lappend ::dialogs $args; return $cancel}; set ::dialogs {}; tk_messageBox -icon error -title LeanCalc -message $::calcConflictMessage; set ::promptAnswer [tk_messageBox -type yesnocancel -icon question -message {Save changes to this workbook?}]"
  check "GUI a refused Save on a changed file, and the unsaved-changes question, show windows with named choices" ((← tk #["set","::dialogs"]) == "{Cancel {Save As...}} {{Don't Save} Cancel Save}" && (← tk #["set","::promptAnswer"]) == "cancel")
  -- The shipped window itself: build it, press its default button, and read the answer.
  script "after 300 {if {[winfo exists .choice.f.buttons.b2]} {set ::choiceText [.choice.f.message cget -text]|[.choice.f.buttons.b0 cget -text]|[.choice.f.buttons.b2 cget -default]; .choice.f.buttons.b2 invoke}}; set ::choiceResult [calcChooseShipped {Question?} {Detail.} 2 1 One Two Three]"
  check "GUI the choice window shows its message and buttons and returns the button pressed" ((← tk #["set","::choiceResult"]) == "2" && (← tk #["set","::choiceText"]) == "Question?|One|active" && (← tk #["winfo","exists",".choice"]) == "0")
  script "lassign [.grid bbox 99 Z] x y w h; set ::editorAligned [expr {[winfo x .grid.editor] == $x && [winfo y .grid.editor] == $y && [winfo width .grid.editor] == $w && [winfo height .grid.editor] == $h}]"
  check "GUI active outline matches cell bounds" ((← tk #["set", "::editorAligned"]) == "1")
  -- Bug 16 of 12 December 2026: real key presses in the last column, scrolled fully right.
  dispatch #["select", "0", "26"]
  script "update; focus -force .grid; update"
  for key in ["equal", "N", "1"] do
    script ("event generate [focus] <KeyPress> -keysym " ++ key ++ "; update")
  let typed ← tk #["set", "::calcDraft"]
  let holder ← tk #["focus"]
  dispatch #["cancel"]
  check "GUI typing in the last column keeps every character" (typed == "=N1" && holder == ".grid.editor")
  script ".grid column Z -width 140; update"
  check "GUI resize keeps an active editor without Tcl errors" ((← tk #["set", "::testErrors"]) == "")
  check "GUI grid strips retain one-pixel thickness and gray color" ((← tk #["image", "height", "calcGridHorizontal"]) == "1" && (← tk #["image", "width", "calcGridVertical"]) == "1" && (← tk #["calcGridHorizontal", "get", "0", "0"]) == "217 217 217" && (← tk #["calcGridVertical", "get", "0", "0"]) == "217 217 217")
  script "wm geometry . 1400x800; .grid column Z -width 220; update"
  check "GUI resizing preserves grid strip dimensions" ((← tk #["image", "width", "calcGridHorizontal"]) == "4096" && (← tk #["image", "height", "calcGridVertical"]) == "4096")
  dispatch #["select","0","1"]
  cmd #["event","generate",".grid","<Shift-Right>"]
  cmd #["event","generate",".grid","<Shift-Down>"]
  cmd #["update"]
  check "GUI Shift-arrows paint a rectangular selection" ((← tk #["llength",← tk #[".grid","tag","cell","has","range"]]) == "4")
  dispatch #["filldown"]
  check "GUI fill updates displayed cells" ((← tk #[".grid","set","1","A"]) == "12")
  dispatch #["addsheet","Totals"]
  dispatch #["type","=Sheet1!A1"]
  dispatch #["apply"]
  check "GUI sheet tabs and cross-sheet results stay synchronized" ((← tk #["set","::calcSheetActive"]) == "1" && (← tk #[".grid","set","0","A"]) == "12")
  cmd #[".sheetbar.tabs.items.t0.label","invoke"]
  check "GUI clicking a sheet tab switches the displayed workbook sheet" ((← model.get).active == 0 && (← tk #[".grid","set","0","A"]) == "12")
  dispatch #["select","4","4"]
  dispatch #["type","=sum("]
  script "focus -force .grid.editor; update; lassign [.grid bbox 0 A] x y w h; event generate .grid <Button-1> -x [expr {$x+8}] -y [expr {$y+8}]; lassign [.grid bbox 1 A] x y w h; event generate .grid <B1-Motion> -x [expr {$x+8}] -y [expr {$y+8}]; event generate .grid <ButtonRelease-1> -x [expr {$x+8}] -y [expr {$y+8}]; update"
  check "GUI formula dragging retains the owner and editor focus" ((← selected.get) == 107 && (← tk #["focus"]) == ".grid.editor" && (← tk #[".formula","get"]) == "=sum(A1:A2" && (← model.get).sheet[107]! == "")
  check "GUI formula dragging highlights the reference rectangle" ((← tk #["llength",← tk #[".grid","tag","cell","has","formulaRange"]]) == "2")
  script "event generate .grid.editor <KeyPress> -keysym parenright; event generate .grid.editor <Return>; update"
  check "GUI closing a picked formula and pressing Return computes the sum" ((← model.get).sheet[107]! == "=sum(A1:A2)" && (← tk #[".grid","set","4","D"]) == "24" && (← selected.get) == 133)
  check "GUI formula picking completes without Tcl errors" ((← tk #["set","::testErrors"]) == "")
  dispatch #["renamesheet","Annual total"]
  check "GUI renamed sheet has a visible tab and active underline" ((← tk #[".sheetbar.tabs.items.t0.label","cget","-text"]) == "Annual total" && (← tk #[".sheetbar.tabs.items.t0.line","cget","-background"]) == "#217346")
  for i in [2:32] do
    model.set (← unwrap (Phase2.addSheet (← model.get) ("Worksheet " ++ toString i)))
  refresh
  script "wm geometry . 640x420; update"
  check "GUI overflow tabs reveal the active sheet in a narrow window" ((← tk #["expr","[lindex [.sheetbar.tabs xview] 0] > 0"]) == "1" && (← tk #["llength",← tk #["winfo","children",".sheetbar.tabs.items"]]) == "32")
  cmd #[".sheetbar.tabs.items.t0.label","invoke"]
  cmd #["update"]
  check "GUI switching to the first tab scrolls it back into view" ((← model.get).active == 0 && (← tk #["expr","[lindex [.sheetbar.tabs xview] 0] == 0"]) == "1")
  check "GUI sheet strip resizes without Tcl errors" ((← tk #["set","::testErrors"]) == "")
  dispatch #["select","0","1"]
  script "focus -force .grid; event generate .grid <Command-b>; update"
  check "GUI Command-B applies bold" ((Presentation.styleAt (← model.get).book[0]! 0).bold)
  cmd #[".toolbar.italic","invoke"]
  check "GUI italic toolbar button applies formatting" ((Presentation.styleAt (← model.get).book[0]! 0).italic)
  script "event generate .grid <Command-u>; update"
  check "GUI Command-U applies underline" ((Presentation.styleAt (← model.get).book[0]! 0).underline)
  script "set ::calcFont {Courier New}; event generate .toolbar.font <<ComboboxSelected>>; update"
  check "GUI font picker applies the selected family" ((Presentation.styleAt (← model.get).book[0]! 0).fontFamily == "Courier New")
  check "GUI toolbar actions complete without Tcl errors" ((← tk #["set","::testErrors"]) == "")
  dispatch #["goto","B1"]
  dispatch #["type","=A1+1"]; dispatch #["apply"]
  script "focus -force .grid; event generate .grid <Command-c>; update"
  dispatch #["goto","D2:E3"]
  script "focus -force .grid; event generate .grid <Command-v>; update"
  check "GUI Command-V fills a selected range and adjusts formula references" ((← model.get).sheet[29]! == "=C2+1" && (← model.get).sheet[56]! == "=D3+1")
  script "event generate .grid <Command-z>; event generate .grid <Command-y>; update"
  check "GUI Command-Y restores a range paste after Undo" ((← model.get).sheet[56]! == "=D3+1")
  script "event generate .grid <Command-Key-1>; update"
  check "GUI Command-1 opens Format Cells" ((← tk #["winfo","exists",".cellformat"]) == "1")
  -- Bug 17 of 12 December 2026: Done must hand the keyboard back to the grid.
  script ".cellformat.body.done invoke; update"
  check "GUI Format Cells Done closes the window and returns the keyboard to the grid" ((← tk #["winfo","exists",".cellformat"]) == "0" && (← tk #["focus"]) == ".grid")
  script "event generate [focus] <Control-Home>; update"
  check "GUI Control-Home returns to A1" ((← selected.get) == 0)
  saved.set (← model.get).book
  script "event generate .grid <Command-w>; update"
  check "GUI Command-W withdraws the document window" ((← tk #["wm","state","."]) == "withdrawn")
  script "::tk::mac::ReopenApplication; update"
  check "GUI Dock reopening restores the document window" ((← tk #["wm","state","."]) == "normal")
  check "GUI expanded shortcuts complete without Tcl errors" ((← tk #["set","::testErrors"]) == "")
  -- Exercise the actual header hit testing, dialog controls and painted text.
  model.set (singleModel (put (put emptySheet 0 "A long sentence that should wrap over several lines") (99*26) "The widest entry is off screen and uses a larger font"))
  model.modify (fun m => Presentation.formatCells m (Phase2.rectangle (99*26) (99*26)) "size:24")
  selected.set 0; selectionAnchor.set none; refresh
  script ".grid xview moveto 0; .grid yview moveto 0; update; lassign [.grid bbox 0 A] x y w h; set ::divider [expr {$x+$w-1}]; event generate .grid <Button-1> -x $::divider -y 10; event generate .grid <ButtonRelease-1> -x $::divider -y 10; update"
  let auto := ((← model.get).book[0]!.columns.find? (·.column == 0)).getD {column:=0}
  let measured := (← tk #["font","measure",cellFont (Presentation.styleAt (← model.get).book[0]! (99*26)) (← defaultFamily.get) (← defaultSize.get),"The widest entry is off screen and uses a larger font"]).toNat!.add 12
  check "GUI divider click fits the widest offscreen entry using its actual font" (auto.width == measured)
  dispatch #["undo"]
  check "GUI auto-fit can be undone" ((← model.get).book[0]!.columns.isEmpty)
  -- Bug 10 of 12 December 2026: with real fonts, the row of a 24-point cell is taller than one line.
  script "update"
  check "GUI row grows to fit large text" (((← tk #[".grid","item","99","-height"]).toNat?.getD 0) ≥ 2 && ((← tk #[".grid","item","0","-height"]).toNat?.getD 0) == 1)
  -- Bug 12 of 12 December 2026: with real fonts, a styled cell and the editor use the
  -- same family and size as an unstyled cell.
  let plainFont ← tk #["font","actual","TkDefaultFont"]
  let styledFont ← tk #["font","actual",cellFont {cell:=0} (← defaultFamily.get) (← defaultSize.get)]
  check "GUI styled cells and the editor use the same font as plain cells" (plainFont != "" && styledFont == plainFont)
  dispatch #["redo"]
  check "GUI auto-fit can be redone" ((← model.get).book[0]!.columns[0]!.width == measured)
  dispatch #["setcolumnwidth","0","105"]
  script "update; lassign [.grid bbox 0 B] x y w h; event generate .grid <Button-1> -x [expr {$x+20}] -y 10; event generate .grid <ButtonRelease-1> -x [expr {$x+20}] -y 10; update"
  let rect ← currentRect
  check "GUI column margin selects the whole column without scrolling to the bottom" (rect.top == 0 && rect.bottom == 99 && rect.left == 1 && rect.right == 1 && (← tk #["lindex",← tk #[".grid","yview"],"0"]) == "0.0")
  script "lassign [.grid bbox 2 #0] x y w h; event generate .grid <Button-1> -x [expr {$x+20}] -y [expr {$y+8}]; event generate .grid <ButtonRelease-1> -x [expr {$x+20}] -y [expr {$y+8}]; update"
  let rect ← currentRect
  check "GUI row margin selects the whole row" (rect.top == 2 && rect.bottom == 2 && rect.left == 0 && rect.right == 25)
  dispatch #["goto","A1"]
  dispatch #["formatcells"]
  script ".cellformat.body.wrap invoke; update"
  check "GUI Format Cells Wrap persists the setting and increases row height" ((Presentation.styleAt (← model.get).book[0]! 0).textLayout == "wrap" && (← tk #[".grid","item","0","-height"]).toNat! > 1 && (← tk #["winfo","ismapped",".grid.text0"]) == "1" && (← tk #["winfo","ismapped",".grid.editor"]) == "0")
  script ".cellformat.body.clip invoke; update"
  check "GUI Clip restores one-line row height and removes wrapping" ((Presentation.styleAt (← model.get).book[0]! 0).textLayout == "clip" && (← tk #[".grid","item","0","-height"]) == "1" && (← tk #["winfo","exists",".grid.text0"]) == "0")
  script ".cellformat.body.overflow invoke; update"
  check "GUI Overflow extends text across empty neighboring cells" ((← tk #["winfo","width",".grid.text0"]).toNat! > 105)
  dispatch #["goto","B1"]; dispatch #["type","occupied"]; dispatch #["apply"]
  cmd #["update"]
  check "GUI Overflow stops at occupied neighboring cells" ((← tk #["winfo","width",".grid.text0"]).toNat! < 105)
  dispatch #["goto","B1"]; dispatch #["type","=IF(1,\"\",\"x\")"]; dispatch #["apply"]
  cmd #["update"]
  check "GUI Overflow also stops at formulas displaying empty text" ((← tk #["winfo","width",".grid.text0"]).toNat! < 105)
  dispatch #["goto","A1"]; dispatch #["format","wrap"]
  let book := (← model.get).book
  let bytes ← unwrap (NativePersistence.encodeChecked book 0)
  let (restored,_) ← unwrap (NativePersistence.decodeBytes bytes)
  check "Text layouts and auto-fit widths survive checked native save and reload" (restored == book)
  dispatch #["undo"]; dispatch #["redo"]
  check "Text layout changes participate in Undo and Redo" ((Presentation.styleAt (← model.get).book[0]! 0).textLayout == "wrap")
  script "destroy .cellformat; update; lassign [.grid bbox 0 A] x y w h; event generate .grid.text0 <Button-1> -x 10 -y 10; event generate .grid.text0 <ButtonRelease-1> -x 10 -y 10; update"
  check "GUI wrapped text remains selectable" ((← selected.get) == 0 && (← tk #["set","::calcEditing"]) == "0")
  check "GUI header and text-layout gestures complete without Tcl errors" ((← tk #["set","::testErrors"]) == "")
  -- Note from test H-A2 of 12 December 2026: after Delete column the selected cell once
  -- showed its formula text. Try the paths a user can take to that state.
  let mut shownAfterDelete : Array String := #[]
  dispatch #["cancel"]
  for viaKeys in [false, true] do
    for pick in [1, 2] do
      model.set (singleModel (put (put (put emptySheet 0 "2") 1 "5") 2 "=A1*3"))
      saved.set (← model.get).book
      selected.set 0; selectionAnchor.set none; refresh
      dispatch #["select", "0", toString (pick+1)]
      script "update; focus -force .grid; update"
      if viaKeys then
        script "event generate .grid <F2>; update; event generate [focus] <Escape>; update"
      dispatch #["select", "0", "2"]
      dispatch #["deletecolumn"]
      script "update"
      shownAfterDelete := shownAfterDelete.push ((← tk #[".grid.editor","get"]) ++ "|" ++ (← tk #["set","::calcEditing"]) ++ "|" ++ (← tk #[".grid","set","0","B"]) ++ "|" ++ (← model.get).sheet[0]! ++ "|" ++ (← model.get).sheet[1]!)
  note ("NOTE after Delete column (editor|editing|B1): " ++ toString shownAfterDelete)
  check "GUI selected cell shows its value, not its formula, after Delete column" (shownAfterDelete.all (fun t => t == "6|0|6|2|=A1*3"))
  guiPasteTests
  -- Bug 14, the rest: the grid shows the end of a chain longer than the depth limit.
  model.set (singleModel ((List.range 2999).foldl (fun s k => put s (k+1) ("=" ++ address k ++ "+1")) (put (Sheet.blank 26000) 0 "1")))
  saved.set (← model.get).book
  selected.set 0; selectionAnchor.set none; refresh
  script "update"
  check "GUI grid shows the end of a 3,000-cell chain" ((← tk #[".grid","set","115","J"]) == "3000" && (← tk #[".grid","set","49","A"]) == "1275")
  cmd #["destroy", "."]
  note s!"{← passed.get} GUI checks passed, {← failed.get} failed."
  if (← failed.get) > 0 then throw <| IO.userError "The desktop suite has failing checks; see tmp/gui-self-test.log."

-- Unlike --navigation-benchmark, this exercises real Tk events and drains
-- redraw/geometry work after EVERY key. It compares both tile sizes in the
-- same window, without opening or changing any user document.
def guiRenderBenchmark : IO Unit := do
  tkInit true
  setupUI
  script "focus -force .grid; update"
  let reportPath ← tk #["file", "normalize", ← tk #["file", "join", ← tk #["file", "dirname", ← tk #["info", "nameofexecutable"]], "..", "..", "..", "LeanCalc-render-benchmark.log"]]
  let mut report := "LeanCalc " ++ releaseName ++ ": real Tk keyboard + repaint benchmark\n"
  IO.FS.writeFile reportPath report
  for (size, label) in [(4096, "strip"), (1, "legacy one-pixel tile"), (4096, "strip repeated")] do
    cmd #["calcGridHorizontal", "configure", "-width", toString size]
    cmd #["calcGridHorizontal", "put", "#d9d9d9", "-to", "0", "0", toString size, "1"]
    cmd #["calcGridVertical", "configure", "-height", toString size]
    cmd #["calcGridVertical", "put", "#d9d9d9", "-to", "0", "0", "1", toString size]
    cmd #["update", "idletasks"]
    let start ← IO.monoNanosNow
    for key in ["Right", "Left", "Down", "Up"] do
      cmd #["event", "generate", ".grid", "<" ++ key ++ ">"]
      cmd #["update", "idletasks"]
    let elapsed := (← IO.monoNanosNow) - start
    if (← selected.get) != 0 then throw <| IO.userError "Benchmark keyboard navigation failed."
    report := report ++ s!"{label}: 4 arrow events + painting, {elapsed / 1000000} ms total; {elapsed / 4000} us/event\n"
    IO.FS.writeFile reportPath report
  cmd #["destroy", "."]
  IO.println report

-- Instrument widget writes while running the real dispatcher without a desktop.
def setupPerformanceTest : IO Unit := do
  tkInit false
  script cellUIScript
  script "proc focus {args} {if {[llength $args]} {set ::testFocus [lindex $args 0]}; return $::testFocus}; set ::testFocus .grid"
  script "proc noop {args} {}; foreach name {.grid.editor .addr .status calcSyncSheets wm} {interp alias {} $name {} noop}; proc calcRevealCell {} {}; proc calcPlaceEditor {} {}; set ::rowWrites 0; array set ::testRows {}; proc .grid {args} {if {[lindex $args 0] eq {item}} {incr ::rowWrites; set ::testRows([lindex $args 1]) [lindex $args 3]}}"

def gridLayoutTests : IO Unit := do
  setupPerformanceTest
  script "set ::testClipboard {}; proc clipboard {op args} {switch -- $op {clear {set ::testClipboard {}} append {append ::testClipboard [lindex $args end]} get {return $::testClipboard}}}"
  -- Font metrics are supplied by Tk in the app; use deterministic metrics here.
  script "proc font {action font args} {return [expr {[string length [lindex $args end]]*[lindex $font 1]}]}"
  let cells := put (put (put emptySheet 0 "short") (99*26) "widest offscreen") 26 "=1+2"
  model.set (singleModel cells)
  model.modify (fun m => Presentation.formatCells m (Phase2.rectangle (99*26) (99*26)) "size:24")
  refresh
  dispatch #["autofit","0"]
  check "Auto-fit measures offscreen entries in their own fonts" ((← model.get).book[0]!.columns[0]!.width == 16*24+12)
  dispatch #["undo"]
  check "Auto-fit is undoable" ((← model.get).book[0]!.columns.isEmpty)
  dispatch #["redo"]
  check "Auto-fit is redoable" ((← model.get).book[0]!.columns[0]!.width == 396)
  dispatch #["headerselect","column","2"]
  check "Column header selects every row" ((← currentRect) == {top:=0,bottom:=99,left:=2,right:=2})
  dispatch #["headerselect","column","4","1"]
  check "Shift column header extends whole columns" ((← currentRect) == {top:=0,bottom:=99,left:=2,right:=4})
  dispatch #["headerselect","row","3"]
  check "Row header selects every column" ((← currentRect) == {top:=3,bottom:=3,left:=0,right:=25})
  dispatch #["headerselect","row","1","1"]
  check "Shift row header extends whole rows in reverse" ((← currentRect) == {top:=1,bottom:=3,left:=0,right:=25})
  dispatch #["expand"]
  dispatch #["headerselect","column","1"]
  check "Column header selection includes expanded sheets" ((← currentRect).bottom == 999)
  dispatch #["goto","A1:B2"]
  for mode in ["wrap","clip","overflow"] do
    dispatch #["format",mode]
    let m ← model.get
    check ("Text layout "++mode++" applies to the entire selected range") ((Phase2.rectangle 0 27).indices.all (fun i => (Presentation.styleAt m.book[0]! i).textLayout == mode))
  let book := (← model.get).book
  let bytes ← unwrap (NativePersistence.encodeChecked book 0)
  let (restored,_) ← unwrap (NativePersistence.decodeBytes bytes)
  check "Native persistence retains text layouts and column widths" (restored == book)
  dispatch #["undo"]
  check "Undo restores the previous text layout" ((Presentation.styleAt (← model.get).book[0]! 0).textLayout == "clip")
  dispatch #["redo"]
  check "Redo restores text overflow" ((Presentation.styleAt (← model.get).book[0]! 0).textLayout == "overflow")
  dispatch #["copy"]; dispatch #["goto","D4:E5"]; dispatch #["paste"]
  check "Copy and paste preserve text layout" ((Presentation.styleAt (← model.get).book[0]! 81).textLayout == "overflow")
  check "Old native styles default to Clip" (((fromJson? (Json.mkObj [("cell",toJson (0 : Nat))]) : Except String Phase2.CellStyle).toOption.map (·.textLayout)) == some "clip")
  check "Non-native exports report loss of text-layout settings" (FileFormats.lossy (← model.get) "table.xlsx" && FileFormats.lossy (← model.get) "table.ods" && !FileFormats.lossy (← model.get) "table.lcalc")
  let invalid := Presentation.formatCells (← model.get) (Phase2.rectangle 0 0) "invalid-layout"
  check "Invalid formatting is rejected by workbook validation" ((Phase2.validateBook invalid.book).toOption.isNone)
  -- Run the shipped Tcl gesture handlers, recording only their command boundary.
  script gridLayoutScript
  script "rename calc calcNative; proc calc {args} {lappend ::gestures $args}; set ::gestures {}; proc .grid {action args} {switch -- $action {identify {switch -- [lindex $args 0] {region {return $::hitRegion} column {return $::hitColumn} row {return 7}}} column {if {[llength $args] == 2} {return 105}}}}; set ::hitRegion heading; set ::hitColumn #3; calcClick 200 10; calcRelease 200 10"
  check "Header click routes through whole-column selection" ((← tk #["lindex",← tk #["set","::gestures"],"0"]) == "headerselect column 2 0")
  script "set ::gestures {}; set ::hitRegion tree; set ::hitColumn #0; calcClick 20 200; calcRelease 20 200"
  check "Margin click routes through whole-row selection" ((← tk #["lindex",← tk #["set","::gestures"],"0"]) == "headerselect row 7 0")
  script "set ::gestures {}; set ::hitRegion separator; set ::hitColumn #2; calcClick 200 10; calcRelease 201 10"
  check "Single divider click auto-fits the column to its left" ((← tk #["lindex",← tk #["set","::gestures"],"0"]) == "autofit 1")
  script "set ::gestures {}; proc calcLayoutRows {} {}; calcClick 200 10; calcDrag 220 10; calcRelease 220 10"
  check "Divider dragging persists a width without triggering auto-fit" ((← tk #["lindex",← tk #["set","::gestures"],"0"]) == "setcolumnwidth 1 105")
  IO.println s!"{← passed.get} grid-layout checks passed."

def navigationBenchmark : IO Unit := do
  setupPerformanceTest
  let mut s := put emptySheet 0 "1"
  for i in [2340:2600] do s := put s i "=SUM(A1:Z90)"
  model.set (singleModel s)
  selected.set 2340
  refresh
  cmd #["set", "::rowWrites", "0"]
  let start ← IO.monoNanosNow
  for _ in [0:10] do
    dispatch #["right"]
    dispatch #["left"]
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"20 navigation actions: {elapsed / 1000000} ms total, {elapsed / 20000} us/action; grid row writes: {← tk #["set", "::rowWrites"]} (headless, 260 SUM formulas)."

def performanceTests : IO Unit := do
  setupPerformanceTest
  refresh
  check "Initial refresh populates all grid rows" ((← tk #["set", "::rowWrites"]) == "100")
  cmd #["set", "::rowWrites", "0"]
  dispatch #["right"]
  dispatch #["left"]
  dispatch #["select", "99", "26"]
  dispatch #["cancel"]
  check "Navigation and cancel never rewrite unchanged grid rows" ((← tk #["set", "::rowWrites"]) == "0" && (← model.get).undo.isEmpty)
  model.set (singleModel (put (put emptySheet 0 "2") 26 "=A1*3"))
  selected.set 0
  refresh
  check "Changed sheet updates only rows with different values" ((← tk #["set", "::rowWrites"]) == "2")
  cmd #["set", "::rowWrites", "0"]
  dispatch #["type", "4"]
  dispatch #["down"]
  check "Committing recalculates dependent rows and the active formula" ((← tk #["lindex", ← tk #["set", "::testRows(1)"], "0"]) == "12" && (← tk #["set", "::calcDisplay"]) == "12" && (← tk #["set", "::calcDraft"]) == "=A1*3" && (← tk #["set", "::rowWrites"]) == "2")
  cmd #["set", "::rowWrites", "0"]
  dispatch #["right"]
  dispatch #["left"]
  check "Returning to a formula reuses its cached result" ((← tk #["set", "::calcDisplay"]) == "12" && (← tk #["set", "::rowWrites"]) == "0")
  dispatch #["undo"]
  check "Undo refreshes dependent formula results" ((← tk #["set", "::calcDisplay"]) == "6")
  dispatch #["redo"]
  check "Redo refreshes dependent formula results" ((← tk #["set", "::calcDisplay"]) == "12")
  cmd #["set", "::rowWrites", "0"]
  dispatch #["type", "=A1+A1+A1"]
  dispatch #["apply"]
  check "Equivalent formula updates its source without rewriting rows" ((← tk #["set", "::calcDraft"]) == "=A1+A1+A1" && (← tk #["set", "::rowWrites"]) == "0")
  dispatch #["clear"]
  check "Clear removes a cached result" ((← tk #["lindex", ← tk #["set", "::testRows(1)"], "0"]) == "" && (← tk #["set", "::calcDisplay"]) == "")
  dispatch #["type", "=1/0"]
  dispatch #["apply"]
  check "Formula errors replace previous cached values" ((← tk #["set", "::calcDisplay"]) == "#DIV/0!")
  let channel ← tk #["file", "tempfile", "performanceTestPath"]
  let base ← tk #["set", "performanceTestPath"]
  cmd #["close", channel]
  IO.FS.removeFile base
  let path := base ++ ".lcalc"
  try
    IO.FS.writeFile path (encode (put emptySheet 0 "=7+8"))
    loadFile path
    refresh
    check "Loading another file replaces stale results" ((← tk #["set", "::calcDisplay"]) == "15" && (← tk #["lindex", ← tk #["set", "::testRows(1)"], "0"]) == "")
    dispatch #["new"]
    check "New sheet clears cached values" ((← tk #["set", "::calcDisplay"]) == "" && (← tk #["lindex", ← tk #["set", "::testRows(0)"], "0"]) == "")
  finally IO.FS.removeFile path
  IO.println s!"{← passed.get} performance regression checks passed (headless widget adapters)."

def phase2InteractionTests : IO Unit := do
  setupPerformanceTest
  script "set ::testClipboard {}; proc clipboard {op args} {switch -- $op {clear {set ::testClipboard {}} append {append ::testClipboard [lindex $args end]} get {return $::testClipboard}}}; proc tk_messageBox {args} {return yes}; proc tk_getOpenFile {args} {return $::testOpenPath}; proc tk_getSaveFile {args} {return $::testSavePath}"
  model.set (singleModel (put (put (put (put emptySheet 0 "2") 1 "=A1*3") 26 "4") 27 "=A2*3"))
  saved.set (← model.get).book
  refresh
  dispatch #["extendmove","right"]
  dispatch #["extendmove","down"]
  check "Shift navigation selects a rectangle" ((← currentRect) == Phase2.rectangle 0 27 && (← paintedSelection.get).length == 4)
  dispatch #["copy"]
  check "Copy does not alter workbook or undo history" ((← model.get).undo.isEmpty && (← cellClipboard.get).isSome)
  dispatch #["select","0","3"]
  dispatch #["paste"]
  check "Clipboard paste shifts relative formulas in the real handler" ((← model.get).sheet[3]! == "=C1*3" && (← tk #["lindex",← tk #["set","::testRows(0)"],"3"]) == "6")
  dispatch #["undo"]
  check "UI undo reverses rectangular paste as one action" ((← model.get).sheet[2]! == "")
  dispatch #["redo"]
  check "UI redo restores the pasted rectangle" ((← model.get).sheet[29]! == "=C2*3")
  dispatch #["select","0","3"]
  dispatch #["extend","2","4"]
  dispatch #["filldown"]
  check "Fill Down handler updates the whole selected rectangle" ((← model.get).sheet[54]! == "2" && (← model.get).sheet[55]! == "=C3*3")
  dispatch #["addsheet","Totals"]
  dispatch #["type","=Sheet1!D1"]
  dispatch #["apply"]
  check "New sheet and cross-sheet formula are connected to the UI" ((← model.get).active == 1 && (← tk #["set","::calcDisplay"]) == "6" && (← tk #["focus"]) == ".grid")
  dispatch #["sheet","0"]
  dispatch #["renamesheet","Inputs"]
  dispatch #["sheet","1"]
  check "Sheet rename updates live cross-sheet formulas" ((← model.get).sheet[0]! == "='Inputs'!D1" && (← tk #["set","::calcDisplay"]) == "6")
  dispatch #["sheet","0"]
  dispatch #["select","0","1"]
  dispatch #["cut"]
  check "Cut leaves source cells intact until Paste" ((← model.get).sheet[0]! == "2")
  dispatch #["sheet","1"]
  dispatch #["select","1","2"]
  dispatch #["paste"]
  check "Cut across sheets moves data and follows incoming references" ((← model.get).sheet[27]! == "2" && (← model.get).book[0]!.cells[0]! == "" && Phase2.cellDisplay (← model.get).book 0 1 == "6")
  dispatch #["undo"]
  check "UI undo restores a cut across sheets" ((← model.get).book[0]!.cells[0]! == "2" && (← model.get).sheet[27]! == "")
  dispatch #["sheet","0"]
  dispatch #["select","0","1"]
  dispatch #["cut"]
  dispatch #["type","9"]
  dispatch #["apply"]
  dispatch #["select","5","1"]
  let rejected ← try dispatch #["paste"]; pure false catch _ => pure true
  check "Stale Cut is rejected without losing data" (rejected && (← model.get).sheet[0]! == "9" && (← model.get).sheet[130]! == "")
  cmd #["set","::testClipboard","5\t6\r\n7\t8\r\n"]
  dispatch #["paste"]
  check "External TSV clipboard pastes as a rectangle" ((← model.get).sheet[130]! == "5" && (← model.get).sheet[157]! == "8")
  dispatch #["select","5","1"]
  dispatch #["insertrow"]
  check "Row insertion handler shifts pasted data" ((← model.get).sheet[130]! == "" && (← model.get).sheet[156]! == "5")
  dispatch #["deleterow"]
  check "Row deletion handler removes the inserted row" ((← model.get).sheet[130]! == "5")
  dispatch #["sheet","1"]
  dispatch #["deletesheet"]
  check "Delete sheet command remains undoable" ((← model.get).book.size == 1)
  dispatch #["undo"]
  check "Undo restores a deleted sheet and activates it" ((← model.get).book.size == 2 && (← model.get).active == 1)
  let channel ← tk #["file","tempfile","phase2Path"]
  let base ← tk #["set","phase2Path"]
  cmd #["close",channel]
  IO.FS.removeFile base
  let path := base ++ ".lcalc"
  let csvChannel ← tk #["file","tempfile","phase2CSVPath"]
  let csvPath ← tk #["set","phase2CSVPath"]
  cmd #["close",csvChannel]
  try
    filePath.set path; original.set (← readOptional path)
    discard <| saveFile false
    let expected := (← model.get).book
    model.set {}
    loadFile path
    refresh
    check "Native save and load preserve every sheet and the active tab" ((← model.get).book == expected && (← model.get).active == 1)
    IO.FS.writeFile path "external edit"
    let rejected ← try discard <| saveFile false; pure false catch _ => pure true
    check "Workbook save still detects external file changes" (rejected && (← IO.FS.readFile path) == "external edit")
    IO.FS.writeFile csvPath "1,\"=2+3\"\r\n4,5\r\n"
    cmd #["set","::testOpenPath",csvPath]
    dispatch #["importcsv"]
    check "CSV import handler replaces only the active sheet" ((← model.get).sheet[0]! == "1" && (← model.get).book[0]! == expected[0]! && (← tk #["lindex",← tk #["set","::testRows(0)"],"1"]) == "=2+3")
    cmd #["set","::testSavePath",csvPath]
    let nativePath ← filePath.get
    dispatch #["exportcsv"]
    check "CSV export writes display text without changing the native path" ((← IO.FS.readFile csvPath) == "1,=2+3\r\n4,5\r\n" && (← filePath.get) == nativePath)
    dispatch #["undo"]
    check "Undo reverses CSV import in one step" ((← model.get).book == expected)
    dispatch #["sheet","0"]
    dispatch #["select","0","3"]
    dispatch #["type","7"]
    dispatch #["apply"]
    dispatch #["sheet","1"]
    check "Cached results refresh after editing a referenced sheet" ((← tk #["set","::calcDisplay"]) == "21")
  finally
    IO.FS.removeFile path
    IO.FS.removeFile csvPath
  IO.println s!"{← passed.get} Phase 2 interaction checks passed (headless widget adapters)."

def formulaPickingTestAdapters : String :=
  "array set ::testCaret {.grid.editor 0 .formula 0}\narray set ::testFirst {.grid.editor -1 .formula -1}\narray set ::testLast {.grid.editor -1 .formula -1}\narray set ::testVar {.grid.editor ::calcDisplay .formula ::calcDraft}\nrename .grid.editor {}\nproc testEntryIndex {widget index} {\n    switch -- $index {\n        insert {return $::testCaret($widget)}\n        end {return [string length [set $::testVar($widget)]]}\n        sel.first {return $::testFirst($widget)}\n        sel.last {return $::testLast($widget)}\n        default {return $index}\n    }\n}\nproc testEntry {widget op args} {\n    switch -- $op {\n        get {return [set $::testVar($widget)]}\n        configure {\n            foreach {name value} $args {\n                if {$name eq {-textvariable}} {set ::testVar($widget) $value}\n            }\n        }\n        index {return [testEntryIndex $widget [lindex $args 0]]}\n        icursor {set ::testCaret($widget) [testEntryIndex $widget [lindex $args 0]]}\n        selection {\n            switch -- [lindex $args 0] {\n                present {return [expr {$::testFirst($widget) >= 0 && $::testLast($widget) > $::testFirst($widget)}]}\n                clear {set ::testFirst($widget) -1; set ::testLast($widget) -1}\n                range {\n                    set ::testFirst($widget) [testEntryIndex $widget [lindex $args 1]]\n                    set ::testLast($widget) [testEntryIndex $widget [lindex $args 2]]\n                }\n            }\n        }\n        insert {\n            set at [testEntryIndex $widget [lindex $args 0]]\n            set text [lindex $args 1]\n            set old [set $::testVar($widget)]\n            set $::testVar($widget) [string cat [string range $old 0 [expr {$at-1}]] $text [string range $old $at end]]\n            set ::testCaret($widget) [expr {$at+[string length $text]}]\n        }\n        delete {\n            set first [testEntryIndex $widget [lindex $args 0]]\n            set last [testEntryIndex $widget [lindex $args 1]]\n            set $::testVar($widget) [string replace [set $::testVar($widget)] $first [expr {$last-1}] {}]\n            set ::testCaret($widget) $first\n        }\n    }\n}\ninterp alias {} .grid.editor {} testEntry .grid.editor\ninterp alias {} .formula {} testEntry .formula\nrename .grid testGridRows\nproc .grid {args} {\n    if {[lindex $args 0] eq {identify}} {\n        lassign $args unused kind x y\n        switch -- $kind {\n            region {return [expr {$x >= 1 && $x <= 26 && $y >= 0 && $y < 100 ? \"cell\" : \"heading\"}]}\n            row {return $y}\n            column {return #$x}\n        }\n    }\n    return [testGridRows {*}$args]\n}\n"

def formulaPickingTests : IO Unit := do
  setupPerformanceTest
  script formulaPickingTestAdapters
  model.set (singleModel (put (put (put (put (put (put emptySheet 0 "1") 1 "2") 26 "3") 27 "4") 52 "5") 53 "6"))
  selected.set 107
  refresh
  dispatch #["type","=sum("]
  cmd #["set","::rowWrites","0"]
  cmd #["calcClick","1","0"]
  check "Picking starts without committing or moving the formula cell" ((← selected.get) == 107 && (← model.get).sheet[107]! == "" && (← model.get).undo.isEmpty && (← tk #["set","::calcDraft"]) == "=sum(A1")
  cmd #["calcDrag","2","2"]
  check "Dragging replaces the temporary reference with a rectangle" ((← tk #["set","::calcDraft"]) == "=sum(A1:B3" && (← paintedFormulaRange.get).length == 6)
  cmd #["calcDrag","2","2"]
  check "Repeated drag motion never duplicates reference text" ((← tk #["set","::calcDraft"]) == "=sum(A1:B3")
  cmd #["calcRelease","2","2"]
  check "Mouse release leaves the draft in its original editor" ((← tk #["focus"]) == ".grid.editor" && (← tk #["set","::calcEditing"]) == "1" && (← tk #["set","::calcPicking"]) == "0" && (← selected.get) == 107)
  check "Formula picking does not rewrite grid values" ((← tk #["set","::rowWrites"]) == "0")
  cmd #[".grid.editor","insert","insert",")"]
  dispatch #["down"]
  check "Closing parenthesis and Return calculate the picked SUM" ((← model.get).sheet[107]! == "=sum(A1:B3)" && Phase2.cellDisplay (← model.get).book 0 107 == "21" && (← selected.get) == 133)
  check "Committing clears reference highlights and picking state" ((← formulaPick.get).isNone && (← paintedFormulaRange.get).isEmpty)
  dispatch #["undo"]
  check "Undo reverses the complete picked formula in one step" ((← model.get).sheet[107]! == "" && (← model.get).sheet[0]! == "1")
  dispatch #["redo"]
  check "Redo restores the picked formula" (Phase2.cellDisplay (← model.get).book 0 107 == "21")
  dispatch #["select","4","4"]
  dispatch #["type","=SUM("]
  cmd #["calcClick","2","2"]
  cmd #["calcDrag","1","0"]
  cmd #["calcRelease","1","0"]
  check "Reverse-direction dragging produces a normalized range" ((← tk #["set","::calcDraft"]) == "=SUM(A1:B3")
  cmd #["calcClick","3","0"]
  cmd #["calcDrag","4","1"]
  cmd #["calcRelease","4","1"]
  check "Picking again replaces the previous range until typing resumes" ((← tk #["set","::calcDraft"]) == "=SUM(C1:D2")
  dispatch #["cancel"]
  check "Escape cancels picking without changing committed content" ((← model.get).sheet[107]! == "=sum(A1:B3)" && (← tk #["set","::calcDraft"]) == "=sum(A1:B3)" && (← paintedFormulaRange.get).isEmpty)
  dispatch #["type","=SUM()"]
  cmd #[".grid.editor","icursor","5"]
  cmd #["calcClick","1","0"]
  cmd #["calcDrag","2","1"]
  cmd #["calcRelease","2","1"]
  check "Picking at the caret preserves the existing formula suffix" ((← tk #["set","::calcDraft"]) == "=SUM(A1:B2)" && (← tk #[".grid.editor","index","insert"]) == "10")
  cmd #[".grid.editor","icursor","end"]
  cmd #["calcClick","3","0"]
  cmd #["calcRelease","3","0"]
  check "Ordinary clicking after a completed formula still commits and navigates" ((← selected.get) == 2 && (← model.get).sheet[107]! == "=SUM(A1:B2)")
  dispatch #["select","4","4"]
  dispatch #["begin"]
  cmd #[".grid.editor","selection","range","5","10"]
  cmd #["calcClick","3","0"]
  cmd #["calcDrag","4","1"]
  cmd #["calcRelease","4","1"]
  check "Picking replaces a selected reference inside an existing formula" ((← tk #["set","::calcDraft"]) == "=SUM(C1:D2)")
  dispatch #["cancel"]
  dispatch #["type","=SUM("]
  cmd #["calcClick","1","0"]
  cmd #["calcDrag","2","1"]
  cmd #["calcRelease","2","1"]
  cmd #[".grid.editor","insert","insert",","]
  cmd #["calcClick","3","0"]
  cmd #["calcDrag","4","1"]
  cmd #["calcRelease","4","1"]
  cmd #[".grid.editor","insert","insert",")"]
  check "Typing a comma permits picking another function argument" ((← tk #["set","::calcDraft"]) == "=SUM(A1:B2,C1:D2)")
  dispatch #["cancel"]
  cmd #[".formula","delete","0","end"]
  cmd #[".formula","insert","0","=SUM("]
  cmd #["focus",".formula"]
  cmd #["calcClick","1","0"]
  cmd #["calcDrag","2","2"]
  cmd #["calcRelease","2","2"]
  check "Formula-bar picking keeps focus and synchronizes both editors" ((← tk #["focus"]) == ".formula" && (← tk #[".formula","get"]) == "=SUM(A1:B3" && (← tk #[".grid.editor","get"]) == "=SUM(A1:B3")
  cmd #[".formula","insert","insert",")"]
  dispatch #["apply"]
  check "Formula-bar picked ranges use the normal commit path" (Phase2.cellDisplay (← model.get).book 0 107 == "21")
  dispatch #["type","="]
  cmd #["calcClick","2","1"]
  cmd #["calcRelease","2","1"]
  check "A single picked cell inserts one address without a colon" ((← tk #["set","::calcDraft"]) == "=B2")
  cmd #[".grid.editor","insert","insert","+"]
  cmd #["calcClick","1","0"]
  cmd #["calcRelease","1","0"]
  check "Picking after an arithmetic operator appends a new reference" ((← tk #["set","::calcDraft"]) == "=B2+A1")
  dispatch #["cancel"]
  dispatch #["type","=SUM("]
  cmd #["calcClick","1","0"]
  cmd #["calcDrag","30","101"]
  cmd #["calcRelease","30","101"]
  check "Dragging outside the grid retains the last valid reference" ((← tk #["set","::calcDraft"]) == "=SUM(A1" && (← selected.get) == 107)
  dispatch #["cancel"]
  check "Quoted strings and quoted sheet names are not insertion slots" ((formulaPickSlot "=IF(1,\"hello\",0)" 10 none).isNone && (formulaPickSlot "='My sheet'!A1" 5 none).isNone)
  check "Unicode and escaped quotes preserve caret insertion boundaries" (formulaPickSlot "=IF(\"λ\"=\"λ\",SUM(),0)" 16 none == some ("=IF(\"λ\"=\"λ\",SUM(","),0)") && insideFormulaQuotes "=\"a\"\"b\"" 4)
  dispatch #["type","ordinary text"]
  cmd #["calcClick","1","0"]
  cmd #["calcRelease","1","0"]
  check "Non-formula editing still commits normally on a cell click" ((← model.get).sheet[107]! == "ordinary text" && (← selected.get) == 0)
  dispatch #["select","4","4"]
  let long := "=SUM(" ++ String.ofList (List.replicate 4089 ' ')
  dispatch #["type",long]
  let rejected ← try
    dispatch #["pickstart","99","26",".grid.editor",toString long.length,"-1","-1"]
    pure false
    catch _ => pure true
  check "Oversized range insertion preserves the draft and original cell" (rejected && (← tk #["set","::calcDraft"]) == long && (← selected.get) == 107 && (← model.get).sheet[107]! == "ordinary text")
  dispatch #["cancel"]
  -- Bug 15 of 12 December 2026: picking a cell on another sheet.
  model.set {book:=#[{name:="First",cells:=put emptySheet 0 "1"},{name:="Other sheet",cells:=put (put emptySheet 0 "5") 27 "7"}]}
  selected.set 2
  refresh
  dispatch #["type","=SUM("]
  dispatch #["sheet","1"]
  check "A sheet tab clicked while a formula is being typed keeps the formula open" ((← model.get).active == 1 && (← model.get).book[0]!.cells[2]! == "" &&
    (← model.get).undo.isEmpty && (← tk #["set","::calcDraft"]) == "=SUM(" && (← tk #["set","::calcEditing"]) == "1" && (← editHome.get) == some (0,2))
  let awayDuring ← tk #["set","::calcAway"]
  cmd #["calcClick","2","1"]
  cmd #["calcRelease","2","1"]
  check "A cell picked on another sheet is added with its sheet name" ((← tk #["set","::calcDraft"]) == "=SUM('Other sheet'!B2" && (← model.get).active == 1)
  cmd #[".formula","insert","end",")"]
  dispatch #["enter"]
  check "Enter stores the formula in the cell it was started in and returns there" ((← model.get).active == 0 && (← model.get).book[0]!.cells[2]! == "=SUM('Other sheet'!B2)" &&
    Phase2.cellDisplay (← model.get).book 0 2 == "7" && (← model.get).book[1]!.cells[0]! == "5" && (← editHome.get).isNone && (← selected.get) == 28)
  -- Hands-on finding of 14 December 2026: no editing box is drawn on the other sheet.
  check "While a cell on another sheet is being picked, the window is told not to draw an editing box there"
    (awayDuring == "1" && (← tk #["set","::calcAway"]) == "0")
  dispatch #["select","0","4"]
  dispatch #["type","=SUM("]
  dispatch #["sheet","1"]
  dispatch #["cancel"]
  check "Escape on the other sheet abandons the formula and returns to its cell" ((← model.get).active == 0 && (← selected.get) == 3 && (← model.get).book[0]!.cells[3]! == "" && (← editHome.get).isNone)
  dispatch #["type","finished"]
  dispatch #["sheet","1"]
  check "A sheet tab clicked while plain text is being typed still stores the text" ((← model.get).active == 1 && (← model.get).book[0]!.cells[3]! == "finished" && (← editHome.get).isNone)
  IO.println s!"{← passed.get} formula-picking checks passed (headless widget adapters)."

def sheetTabsTestAdapters : String :=
  "array set ::tabOptions {}\nset ::tabWrites 0\nproc calcRevealSheet {} {}\nproc tabWidget {name op args} {\n    switch -- $op {\n        configure {incr ::tabWrites; foreach {k v} $args {dict set ::tabOptions($name) $k $v}}\n        cget {return [dict get $::tabOptions($name) [lindex $args 0]]}\n        invoke {uplevel #0 [dict get $::tabOptions($name) -command]}\n    }\n}\nproc frame {name args} {incr ::tabWrites; set ::tabOptions($name) $args; interp alias {} $name {} tabWidget $name}\nproc button {name args} {frame $name {*}$args}\nproc pack {args} {}\nproc bind {args} {}\nproc winfo {op name} {\n    switch -- $op {\n        exists {return [info exists ::tabOptions($name)]}\n        children {\n            set result {}\n            foreach key [array names ::tabOptions $name.*] {\n                if {[string first . [string range $key [expr {[string length $name]+1}] end]] < 0} {lappend result $key}\n            }\n            return $result\n        }\n    }\n}\nproc destroy {name} {\n    foreach key [array names ::tabOptions $name*] {rename $key {}; unset ::tabOptions($key)}\n}\n"

def saveTabsTests : IO Unit := do
  setupPerformanceTest
  script "proc tk_getSaveFile {args} {set ::saveOptions $args; return $::saveTestPath}; proc tk_messageBox {args} {return yes}"
  let channel ← tk #["file","tempfile","saveTestBase"]
  let base := (← IO.FS.realPath (← tk #["set","saveTestBase"])).toString
  cmd #["close",channel]
  let csv := base ++ ".csv"
  let upper := base ++ "-upper.CSV"
  let native := base ++ ".lcalc"
  try
    model.set (singleModel (put (put emptySheet 0 "=2+3") 1 "a,\"λ\""))
    model.set (← unwrap (Phase2.addSheet (← model.get) "Other"))
    model.modify (fun m => {m with active:=0})
    selected.set 0
    refresh
    cmd #["set","::saveTestPath",csv]
    let persisted ← saveFile true
    -- Bug 21 of 14 December 2026: Save As starts in the document's own folder.
    let untitledOptions ← tk #["set","::saveOptions"]
    discard <| saveFile true
    let folder := ((System.FilePath.mk csv).parent.getD ".").toString
    check "Save As opens in the folder of the open document, and names no folder for a new workbook"
      ((← tk #["dict","exists",untitledOptions,"-initialdir"]) == "0" &&
       (← tk #["dict","get",← tk #["set","::saveOptions"],"-initialdir"]) == folder)
    check "Save As with a CSV suffix writes quoted UTF-8 CSV values" ((← IO.FS.readFile csv) == "5,\"a,\"\"λ\"\"\"\r\n")
    check "Confirmed CSV Save As becomes the saved document path" (persisted && (← filePath.get) == csv && (← model.get).book == (← saved.get))
    check "Save dialog permits both native and CSV filename extensions" ((← tk #["dict","get",← tk #["set","::saveOptions"],"-filetypes"]) == FileFormats.saveTypes)
    cmd #["set","::saveTestPath",native]
    let persisted ← saveFile true
    let bytes ← IO.FS.readBinFile native
    check "Native Save As still persists all sheets and marks the workbook saved" (persisted && (Phase2.decodeBook (← IO.FS.readFile native)).toOption == some ((← model.get).book,0) && (← saved.get) == (← model.get).book)
    dispatch #["type","=3+4"]
    cmd #["set","::saveTestPath",upper]
    discard <| saveFile true
    check "Uppercase CSV extension also exports and commits the pending draft" ((← IO.FS.readFile upper) == "7,\"a,\"\"λ\"\"\"\r\n" && (← model.get).sheet[0]! == "=3+4")
    check "CSV Save As updates its conflict baseline and leaves the earlier native file intact" ((← filePath.get) == upper && (← original.get) == some (← IO.FS.readBinFile upper) && (← IO.FS.readBinFile native) == bytes)
    check "Confirmed CSV save retains the in-memory workbook" ((← model.get).book.size == 2 && (← model.get).sheet[0]! == "=3+4" && (← saved.get) == (← model.get).book)
    let persisted ← saveFile false
    check "Save after CSV Save As overwrites the same CSV" (persisted && (← filePath.get) == upper && (← IO.FS.readFile upper).startsWith "7,")
    cmd #["set","::saveTestPath",""]
    let cancelled ← saveFile true
    check "Cancelling Save As leaves existing files unchanged" (!cancelled && (← filePath.get) == upper && (← IO.FS.readFile upper).startsWith "7,")
    filePath.set ""
    dispatch #["type","9"]
    cmd #["set","::saveTestPath",csv]
    let discarded ← mayDiscard
    check "CSV save-before-close proceeds only after the loss warning is accepted" (discarded && (← model.get).sheet[0]! == "9" && (← model.get).book.size == 2)
    model.modify (fun m => {m with active:=1})
    refresh
    dispatch #["type","42"]
    discard <| saveFile true
    check "CSV Save As exports the active sheet rather than the first sheet" ((← IO.FS.readFile csv) == "42\r\n")
    -- Bug 6 of 12 December 2026: the macOS Save window adds the default extension after
    -- one the user typed.
    check "A typed extension wins over the one the Save window adds" (
      FileFormats.typedSavePath "/tmp/W6.xlsx.lcalc" "Untitled.lcalc" "lcalc" == "/tmp/W6.xlsx" &&
      FileFormats.typedSavePath "/tmp/data.CSV.lcalc" "W1.lcalc" "lcalc" == "/tmp/data.CSV" &&
      FileFormats.typedSavePath "/tmp/W6.lcalc" "Untitled.lcalc" "lcalc" == "/tmp/W6.lcalc" &&
      FileFormats.typedSavePath "/tmp/W6.xlsx" "Untitled.lcalc" "lcalc" == "/tmp/W6.xlsx" &&
      FileFormats.typedSavePath "/tmp/v1.2.lcalc" "Untitled.lcalc" "lcalc" == "/tmp/v1.2.lcalc" &&
      FileFormats.typedSavePath "/tmp/old.xlsx.lcalc" "old.xlsx.lcalc" "lcalc" == "/tmp/old.xlsx.lcalc" &&
      FileFormats.typedSavePath "/tmp/W6.ods.xlsx" "W1.xlsx" "xlsx" == "/tmp/W6.ods" &&
      FileFormats.typedSavePath "" "Untitled.lcalc" "lcalc" == "")
    cmd #["set","::saveTestPath",base ++ "-typed.tsv.csv"]
    let persisted ← saveFile true
    check "Save As keeps a typed extension when the Save window adds its own" (persisted && (← filePath.get) == base ++ "-typed.tsv" &&
      (← IO.FS.readFile (base ++ "-typed.tsv")) == "42\r\n" && !(← (System.FilePath.mk (base ++ "-typed.tsv.csv")).pathExists))
    script "proc tk_messageBox {args} {if {[string match {*already exists*} $args]} {return no}; return yes}"
    cmd #["set","::saveTestPath",base ++ "-upper.CSV.tsv"]
    let persisted ← saveFile true
    check "Save As asks before replacing the file named by a typed extension" (!persisted && (← filePath.get) == base ++ "-typed.tsv" &&
      (← IO.FS.readFile upper) != "42\r\n")
  finally
    for path in [base,csv,upper,native,base ++ "-typed.tsv",base ++ "-typed.tsv.csv",base ++ "-upper.CSV.tsv"] do
      if ← (System.FilePath.mk path).pathExists then IO.FS.removeFile path
  script sheetTabsScript
  script sheetTabsTestAdapters
  model.set (singleModel emptySheet)
  selected.set 0
  refresh
  check "A workbook renders one visible named sheet tab" ((← tk #["set","::calcSheetNames"]) == "Sheet1" && (← tk #[".sheetbar.tabs.items.t0.label","cget","-text"]) == "Sheet1")
  dispatch #["addsheet","Annual total"]
  check "Adding a sheet creates its named tab and marks it active" ((← tk #["set","::calcSheetActive"]) == "1" && (← tk #[".sheetbar.tabs.items.t1.label","cget","-text"]) == "Annual total" && (← tk #[".sheetbar.tabs.items.t1.line","cget","-background"]) == "#217346")
  dispatch #["type","123"]
  cmd #[".sheetbar.tabs.items.t0.label","invoke"]
  check "Clicking a tab commits a pending draft and switches sheets" ((← model.get).active == 0 && (← model.get).book[1]!.cells[0]! == "123" && (← tk #["set","::calcSheetActive"]) == "0")
  check "Switching tabs removes the old active underline" ((← tk #[".sheetbar.tabs.items.t1.line","cget","-background"]) == "#f3f5f4")
  cmd #["set","::tabWrites","0"]
  dispatch #["right"]
  dispatch #["left"]
  check "Cell navigation leaves unchanged sheet tabs untouched" ((← tk #["set","::tabWrites"]) == "0")
  let name := "λ; $data {ok}"
  dispatch #["renamesheet",name]
  check "Renaming a sheet updates its tab with literal Unicode and punctuation" ((← tk #[".sheetbar.tabs.items.t0.label","cget","-text"]) == name)
  dispatch #["deletesheet"]
  check "Deleting a sheet removes its tab and selects the remaining sheet" ((← tk #["set","::calcSheetNames"]) == "{Annual total}" && (← tk #["winfo","exists",".sheetbar.tabs.items.t1"]) == "0")
  dispatch #["undo"]
  check "Undo restores deleted sheet tabs and the active indicator" ((← tk #["llength",← tk #["set","::calcSheetNames"]]) == "2" && (← tk #["set","::calcSheetActive"]) == toString (← model.get).active)
  IO.println s!"{← passed.get} save-and-tabs checks passed (headless widget adapters)."

def stage3InteractionTests : IO Unit := do
  setupPerformanceTest
  model.set (singleModel (put (put (put (put emptySheet 0 "2") 1 "second") 26 "1") 27 "first"))
  selected.set 0
  refresh
  dispatch #["format","currency"]
  check "Format command updates display without changing the formula source" ((← tk #["set","::calcDisplay"]) == "$2.00" && (← model.get).sheet[0]! == "2")
  dispatch #["format","font:mono"]
  check "Font command persists a cell font choice" ((Presentation.styleAt (← model.get).book[0]! 0).fontFamily == "mono")
  selectionAnchor.set (some 1)
  selected.set 26
  refresh
  dispatch #["sortup"]
  check "Sort command moves selected rows and their formats" ((← model.get).sheet[1]! == "first" && (Presentation.styleAt (← model.get).book[0]! 26).numberFormat == "currency")
  dispatch #["undo"]
  check "Undo command restores the original row order" ((← model.get).sheet[1]! == "second")
  dispatch #["find","FIRST"]
  check "Find command selects matching cell text" ((← selected.get) == 27)
  dispatch #["filter","first"]
  check "Filter command records a temporary view without changing contents" ((← filterText.get) == "first" && (← model.get).sheet[1]! == "second")
  dispatch #["clearfilter"]
  dispatch #["expand"]
  dispatch #["select","999","26"]
  dispatch #["type","=SUM(A1:A2)"]
  dispatch #["apply"]
  check "Expanded-grid commands edit and calculate cell Z1000" ((← model.get).sheet.size == 26000 && (← tk #["set","::calcDisplay"]) == "3" && (← selected.get) == 25999)
  dispatch #["down"]
  check "Expanded-grid navigation stops at the actual sheet boundary" ((← selected.get) == 25999 && (← filterText.get) == "")
  -- Bug fixes of 13 December 2026.
  check "Validation and conditional-format windows ask a proper question" (objectPrompt "validation" == "Name for this validation rule" &&
    objectPrompt "condition" == "Name for this conditional format" && ["name","validation","condition","chart","pivot","image"].all fun kind => objectPrompt kind != kind ++ " title")
  model.set (singleModel (put emptySheet 0 "Item"))
  selected.set 0
  refresh
  dispatch #["next"]
  dispatch #["next"]
  dispatch #["enter"]
  let afterFirstRun ← selected.get
  dispatch #["next"]
  dispatch #["enter"]
  check "Enter after a run of Tabs goes to the next row in the starting column" (afterFirstRun == 26 && (← selected.get) == 52)
  dispatch #["right"]
  dispatch #["enter"]
  let plainEnter ← selected.get
  dispatch #["next"]
  dispatch #["select","4","4"]
  dispatch #["enter"]
  check "Enter with no Tab run, or after a click, goes straight down" (plainEnter == 79 && (← selected.get) == 133)
  check "Formatted cells and the editor are given the same default font family as plain cells" (
    (cellFont {cell:=0,bold:=true} ".SystemFamily").startsWith ".SystemFamily 13 bold" &&
    (cellFont {cell:=0,fontFamily:="mono"} ".SystemFamily").startsWith "Menlo" && (← defaultFamily.get) == "Helvetica" &&
    cellFont {cell:=0} ".SystemFamily" 10 == ".SystemFamily 10 normal roman" && toolkitSize 13 10 == 10 && toolkitSize 24 10 == 18 &&
    toolkitSize 6 10 == 5 && toolkitSize 13 (-13) == -13 && toolkitSize 18 == 18)
  -- Bug 16 of 12 December 2026: keys that reach the grid while a cell is being edited
  -- are added to the edit; they used to start it again.
  model.set (singleModel (put emptySheet 13 "7"))
  selected.set 25
  refresh
  cmd #["calcTyped","=","0"]
  cmd #["calcTyped","N","0"]
  cmd #["calcTyped","1","0"]
  let draft ← tk #["set","::calcDraft"]
  dispatch #["enter"]
  check "Keys sent to the grid during an edit extend the edit" (draft == "=N1" && (← model.get).sheet[25]! == "=N1" && Phase2.cellDisplay (← model.get).book 0 25 == "7")
  cmd #["calcTyped","x","0"]
  check "The first key on a cell still starts a new entry" ((← tk #["set","::calcDraft"]) == "x" && (← tk #["set","::calcEditing"]) == "1")
  dispatch #["cancel"]
  -- Bug 8 of 12 December 2026: the window size is remembered between runs.
  check "Only a usable window size is ever remembered" (windowSize "900x700+10+20" == some "900x700" && windowSize "1200x800-30+5" == some "1200x800" &&
    windowSize "1080x680" == some "1080x680" && windowSize "1x1+0+0" == none && windowSize "900x700; exec rm" == none &&
    windowSize "" == none && windowSize "99999x700" == none && windowSize "/etc/passwd" == none)
  let sizeFile := System.FilePath.mk ((← IO.FS.realPath (← tk #["file","dirname",← tk #["file","normalize","tmp/x"]])).toString) / "window-size-test" / "window-size.txt"
  if ← sizeFile.pathExists then IO.FS.removeFile sizeFile
  -- This group runs without a window. Load the two window scripts under test into a
  -- namespace of their own, so that the grid code of this group does not start using
  -- their drawing procedures, and make only the procedures under test visible.
  script "namespace eval ::tk::mac {}; proc bind {args} {}; proc winfo {what args} {switch -- $what {screenwidth {return 1512} screenheight {return 982} default {return 0}}}"
  script "proc unknown {args} {return {}}"
  script ("namespace eval ::shipped {" ++ gridLayoutScript ++ "\n}")
  script ("namespace eval ::shipped {" ++ shortcutsScript ++ "\n}")
  script "rename unknown {}; foreach name {calcWindowPlacement calcPlaceWindow calcClipboardLines calcDocumentPath calcConflictChoice calcSaveConflict} {interp alias {} $name {} ::shipped::$name}"
  script "set ::wmCalls {}; interp alias {} wm {}; proc wm {args} {if {$args eq {geometry .}} {return 900x700+10+20}; lappend ::wmCalls $args; return {}}; proc tk_messageBox {args} {return no}"
  restoreWindowSize
  let first ← tk #["set","::wmCalls"]
  windowSizeFile.set (some sizeFile)
  dispatch #["close"]
  let stored ← try IO.FS.readFile sizeFile catch _ => pure "none"
  cmd #["set","::wmCalls",""]
  restoreWindowSize
  let second ← tk #["set","::wmCalls"]
  IO.FS.writeFile sizeFile "../../etc x 12\n"
  cmd #["set","::wmCalls",""]
  restoreWindowSize
  let third ← tk #["set","::wmCalls"]
  windowSizeFile.set none
  IO.FS.removeFile sizeFile
  let screen := #[← tk #["winfo","screenwidth","."], ← tk #["winfo","screenheight","."]]
  let standard := "{geometry . " ++ (← tk (#["calcWindowPlacement",""] ++ screen)) ++ "}"
  let restored := "{geometry . " ++ (← tk (#["calcWindowPlacement","900x700"] ++ screen)) ++ "}"
  check "Closing stores the window size and the next start restores it" (first == standard && stored == "900x700\n" &&
    second == restored && third == standard)
  -- Review feedback of 14 December 2026, MAC-4: the first window is a usable size, centred, on screen.
  check "The start-up window is a usable size, centred and never larger than the screen"
    ((← tk #["calcWindowPlacement","","1512","982"]) == "1134x765+189+72" &&
     (← tk #["calcWindowPlacement","900x700","1512","982"]) == "900x700+306+94" &&
     (← tk #["calcWindowPlacement","2000x1500","800","600"]) == "760x480+20+40" &&
     (← tk #["calcWindowPlacement","","3840","2160"]) == "1600x1000+1120+386" &&
     (← tk #["calcWindowPlacement","x; exit","1512","982"]) == "1134x765+189+72")
  -- MAC-2: the window shown when Save finds the file changed on disk.
  script ("proc wm {args} {return $::fakeTitle}; set ::fakeTitle {* LeanCalc " ++ releaseName ++ " - /tmp/my book.lcalc}")
  let tied ← tk #["calcDocumentPath"]
  script ("set ::fakeTitle {LeanCalc " ++ releaseName ++ " - Untitled}")
  let untied ← tk #["calcDocumentPath"]
  check "The file-changed window knows the workbook's file and what each button sends"
    (tied == "/tmp/my book.lcalc" && untied == "" &&
     (← tk #["calcConflictChoice","0","/tmp/my book.lcalc"]) == "calc saveas" &&
     (← tk #["calcConflictChoice","1","/tmp/my book.lcalc"]) == "calc opendocuments {/tmp/my book.lcalc}" &&
     (← tk #["calcConflictChoice","2","/tmp/my book.lcalc"]) == "" &&
     (← tk #["calcConflictChoice","1",""]) == "" && (← tk #["calcConflictChoice","-1","/x"]) == "")
  script "proc ::shipped::calcChoose {message detail default cancel args} {lappend ::dialogs [list $args [lindex $args $default] [lindex $args $cancel]]; return $::pick}; proc after {args} {lappend ::sent [lrange $args 1 end]}; set ::dialogs {}; set ::sent {}"
  script "set ::fakeTitle {LeanCalc 0.6.2 - /tmp/a.lcalc}; foreach ::pick {0 1 2 -1} {calcSaveConflict}; set ::fakeTitle {LeanCalc 0.6.2 - Untitled}; foreach ::pick {0 1} {calcSaveConflict}"
  check "The file-changed window offers Save As, Reload and Cancel, and no Reload for a workbook with no file"
    ((← tk #["lindex",← tk #["set","::dialogs"],"0"]) == "{Reload Cancel {Save As...}} {Save As...} Cancel" &&
     (← tk #["lindex",← tk #["set","::dialogs"],"4"]) == "{Cancel {Save As...}} {Save As...} Cancel" &&
     (← tk #["set","::sent"]) == "{{calc opendocuments /tmp/a.lcalc}} {{calc saveas}} {{calc saveas}}")
  script "proc ::shipped::calcChoose {message detail default cancel args} {return $::pick}; set ::answers {}; foreach ::pick {0 1 2 -1} {lappend ::answers [::shipped::calcSavePrompt]}"
  check "The unsaved-changes window reads Don't Save, Cancel, Save and answers as the old one did" ((← tk #["set","::answers"]) == "no cancel yes cancel")
  -- MAC-5: text of several lines pasted while a cell is being edited.
  check "Text counts as several lines only when a line break is inside it"
    ((← tk #["calcClipboardLines","one\ntwo\nthree"]) == "3" && (← tk #["calcClipboardLines","one\r\ntwo\r\n"]) == "2" &&
     (← tk #["calcClipboardLines","a\rb"]) == "2" && (← tk #["calcClipboardLines","one\n"]) == "0" &&
     (← tk #["calcClipboardLines","one\ttwo"]) == "0" && (← tk #["calcClipboardLines",""]) == "0")
  IO.println s!"{← passed.get} Phase 3 interaction checks passed."

def featureInteractionTests : IO Unit := do
  setupPerformanceTest
  script objectUIScript
  script "proc calcObjectsStart {name} {}; proc calcObjectPage {index title} {return .objects.p$index}; proc canvas {name args} {interp alias {} $name {} noop}; proc pack {args} {}; namespace eval ttk {}; proc ttk::label {args} {}; proc calcObjectImage {frame data} {set ::imageData $data}"
  let cells := put (put emptySheet 0 "2") 26 "4"
  model.set (singleModel cells); selected.set 26; selectionAnchor.set (some 0); refresh
  dispatch #["name","Revenue"]
  check "Named-range menu saves the selected rectangle" ((← model.get).book[0]!.objects[0]!.last == 26)
  dispatch #["function","DOUBLE(X)=X*2"]
  check "Custom-function menu defines a callable function" (Phase2.cellDisplay (Phase2.editCell (← model.get) 1 "=DOUBLE(SUM(Revenue))").book 0 1 == "12")
  dispatch #["validation","Bounded","number,0,10"]
  cmd #["set","::calcDraft","11"]
  let failed ← try commit; pure false catch _ => pure true
  check "Rejected cell validation preserves the workbook and draft" (failed && (← model.get).sheet[26]! == "4" && (← tk #["set","::calcDraft"]) == "11")
  dispatch #["cancel"]
  dispatch #["condition","Positive",">,0,green"]
  check "Conditional-format menu paints matching cells" ((← paintedConditions.get).length == 2)
  dispatch #["chart","Revenue chart","bar"]
  check "Chart menu stores a source range and renders through canvas commands" ((← model.get).book[0]!.objects[4]!.kind == "chart")
  dispatch #["undo"]
  check "Undo removes a newly inserted chart" ((← model.get).book[0]!.objects.size == 4)
  dispatch #["redo"]
  dispatch #["removeobject","5"]
  check "Object removal uses one reversible workbook edit" ((← model.get).book[0]!.objects.size == 4)
  IO.FS.withTempDir fun dir => do
    let path := (dir / "functions.json").toString
    dispatch #["exportfunctions",path]
    model.set (singleModel emptySheet); selected.set 0; selectionAnchor.set none; refresh
    dispatch #["importfunctions",path]
    check "Function-pack menus round-trip declarative definitions" (Phase2.cellDisplay (Phase2.editCell (← model.get) 0 "=DOUBLE(7)").book 0 0 == "14")
  script "set bytes [binary decode base64 iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAYAAAAfFcSJAAAADUlEQVR4nGMQa83+DwADwQIGhkJ1vwAAAABJRU5ErkJggg==]; calcCheckPNG $bytes"
  check "PNG preflight accepts a small valid header" true
  let bad ← tk #["catch","calcCheckPNG not-a-png"]
  check "PNG preflight rejects non-image input" (bad == "1")
  let tooBig ← tk #["catch","calcCheckPNG [string replace $bytes 16 23 [binary format II 100000 100000]]"]
  check "PNG preflight rejects excessive decoded dimensions" (tooBig == "1")
  let picture := ByteArray.mk #[0x89,0x50,0x4E,0x47,0x0D,0x0A,0x1A,0x0A]
  let ask := fun answers => (advance {} (.insertImage (some "picture.png")) answers).2.back?
  check "Insert PNG image reads the picture with the app's own file tool"
    (base64 picture == "iVBORw0KGgo=" && base64 (picture.push 255) == "iVBORw0KGgr/" && base64 ⟨#[]⟩ == "" &&
     (ask #[.text ""] matches some (.ask (.fileSize "picture.png"))) &&
     (ask #[.text "",.text "8"] matches some (.ask (.readFile "picture.png"))) &&
     (ask #[.text "",.text "8",.bytes picture] matches some (.ask (.window #["calcCheckPicture","iVBORw0KGgo="]))) &&
     !(ask #[.text "",.text "1400001"] matches some (.ask _)))
  let s := put (put (put (put emptySheet 0 "Group") 1 "Value") 26 "A") 27 "3"
  model.set (singleModel s); selected.set 27; selectionAnchor.set (some 0); refresh
  dispatch #["pivot","Summary","A,B,SUM"]
  check "Pivot menu creates and activates a summary sheet" ((← model.get).active == 1 && Phase2.cellDisplay (← model.get).book 1 27 == "3")
  dispatch #["refreshpivot"]
  check "An unchanged pivot refresh does not add undo history" ((← model.get).undo.length == 1)
  IO.println s!"{← passed.get} Phase 5 interaction checks passed."

def documentOpenTests : IO Unit := do
  setupPerformanceTest
  script "proc raise {args} {}; set ::openAnswer cancel; set ::openMessages {}; proc tk_messageBox {args} {lappend ::openMessages $args; return $::openAnswer}; proc tk_getSaveFile {args} {return {}}"
  IO.FS.withTempDir fun dir => do
    let dir ← IO.FS.realPath dir
    let a := (dir / "Annual λ $[set injected 1] {draft};.lcalc").toString
    let b := (dir / "second.lcalc").toString
    let bad := (dir / "broken.lcalc").toString
    let csv := (dir / "values.CSV").toString
    let ods := (dir / "sheet.ods").toString
    let ba := Phase2.singleBook (put emptySheet 0 "12")
    let bb := Phase2.singleBook (put emptySheet 0 "34")
    IO.FS.writeFile a (Phase2.encodeBook ba 0)
    IO.FS.writeFile b (Phase2.encodeBook bb 0)
    IO.FS.writeFile bad "not a workbook"
    IO.FS.writeFile csv "Value,Formula\r\n5,=2+2\r\n"
    IO.FS.writeBinFile ods (← OpenDocument.bytes bb)
    model.set {}; saved.set (Phase2.singleBook emptySheet); selected.set 0; refresh
    cmd #["::tk::mac::OpenDocument",a]
    cmd #["update","idletasks"]
    check "Finder open requests wait until the interface is ready" ((← model.get).sheet[0]! == "" && (← tk #["llength",← tk #["set","::calcDocumentBatches"]]) == "1")
    cmd #["calcDocumentsReady"]
    cmd #["update","idletasks"]
    check "Queued Finder requests open a native workbook after startup" ((← model.get).book == ba && (← filePath.get) == a)
    check "Dropped paths preserve Unicode spaces and Tcl metacharacters" ((← tk #["info","exists","injected"]) == "0")
    cmd #["set","::calcDraft","99"]
    cmd #["::tk::mac::OpenDocument",b]
    cmd #["update","idletasks"]
    check "Cancel keeps pending edits when another file is dropped" ((← model.get).sheet[0]! == "99" && (← filePath.get) == a)
    check "Cancelled drops do not overwrite the original file" ((← IO.FS.readFile a) == Phase2.encodeBook ba 0)
    cmd #["set","::openAnswer","no"]
    cmd #["::tk::mac::OpenDocument",b]
    cmd #["update","idletasks"]
    check "Discard opens a file dropped onto a running app" ((← model.get).book == bb && (← model.get).undo.isEmpty)
    let before ← model.get
    let failed ← try dispatch #["opendocuments",bad]; pure false catch _ => pure true
    check "Invalid dropped workbooks leave the current workbook intact" (failed && (← model.get).book == before.book && (← filePath.get) == b)
    let failed ← try dispatch #["opendocuments",(dir / "missing.lcalc").toString]; pure false catch _ => pure true
    check "Missing dropped files leave the current workbook intact" (failed && (← model.get).book == before.book)
    let failed ← try dispatch #["opendocuments",a,b]; pure false catch _ => pure true
    check "Multiple-file drops are rejected without silently replacing workbooks" (failed && (← model.get).book == before.book)
    let failed ← try dispatch #["opendocuments","unsupported.zip"]; pure false catch _ => pure true
    check "Unsupported file types receive a clear rejection" failed
    dispatch #["opendocuments",csv]
    check "Dropped CSV files retain their original path and saved baseline" ((← filePath.get) == csv && (← original.get).isSome && (← saved.get) == (← model.get).book && (← model.get).sheet[26]! == "5")
    check "Dropped CSV formula-looking fields remain literal text" ((← model.get).sheet[27]! == "'=2+2")
    dispatch #["type","pending"]
    cmd #["set","::openAnswer","cancel"]
    dispatch #["opendocuments",a]
    check "Cancelling the save prompt cancels the document switch" ((← filePath.get) == csv && (← model.get).sheet[26]! == "5")
    cmd #["set","::openAnswer","no"]
    dispatch #["opendocuments",ods]
    check "Dropped ODS files retain their path for ordinary Save" ((← model.get).sheet[0]! == "34" && (← filePath.get) == ods && (← saved.get) == (← model.get).book)
    cmd #["set","::calcDocumentsBusy","1"]
    cmd #["::tk::mac::OpenDocument",a]
    cmd #["update","idletasks"]
    check "Document events cannot reenter an in-progress open dialog" ((← model.get).sheet[0]! == "34" && (← tk #["set","::calcDocumentsScheduled"]) == "0")
    cmd #["set","::calcDocumentsBusy","0"]
    cmd #["calcScheduleDocuments"]
    cmd #["update","idletasks"]
    check "Deferred document events resume after the current operation" ((← model.get).book == ba)
    cmd #["set","::calcDraft","88"]
    cmd #["set","::openAnswer","yes"]
    dispatch #["opendocuments",b]
    let (savedA,_) ← unwrap (Phase2.decodeBook (← IO.FS.readFile a))
    check "Save-before-open persists edits before installing the dropped workbook" (savedA[0]!.cells[0]! == "88" && (← model.get).book == bb)
  check "A quoted field with a comma does not make a semicolon file read as comma-separated"
    ((FileFormats.csvInput "1;\"Smith, John\"\r\n2;\"Doe, Jane\"\r\n").2 == ';' && (FileFormats.csvInput "1;2,5\r\n2,5;\"a;b\"\r\n").2 == ';' &&
     (FileFormats.csvInput "x,\"a,b;c;d\"\r\n").2 == ',' && (FileFormats.csvInput "Item;Size\nPipe;12\"\nBolt;3,5\"\n").2 == ';')
  IO.println s!"{← passed.get} document-open checks passed."

def fileFormatTests (numbers : Bool := false) : IO Unit := do
  setupPerformanceTest
  script "set ::saveAnswer yes; set ::saveMessages {}; set ::saveDialogs 0; proc tk_messageBox {args} {lappend ::saveMessages $args; return $::saveAnswer}; proc tk_getSaveFile {args} {incr ::saveDialogs; return {}}"
  check "CSV detects semicolons outside quoted comma-containing fields" ((FileFormats.csvInput "name;value\r\n\"a,b\";12\r\n").2 == ';')
  check "CSV detects commas outside quoted semicolon-containing fields" ((FileFormats.csvInput "name,value\n\"a;b\",12\n").2 == ',')
  check "CSV removes a UTF-8 BOM and honors Excel separator directives" (FileFormats.csvInput "\uFEFFsep=;\r\n1;2\r\n" == ("1;2\r\n",';'))
  check "Ambiguous one-column CSV defaults to comma" ((FileFormats.csvInput "one\ntwo\n").2 == ',')
  check "Only existing foreign XLSX and Numbers files need the provenance warning" (FileFormats.needsForeignWarning "A.XLSX" true false && FileFormats.needsForeignWarning "a.numbers" true false && !FileFormats.needsForeignWarning "a.xlsx" false false && !FileFormats.needsForeignWarning "a.xlsx" true true && !FileFormats.needsForeignWarning "a.csv" true false)
  check "Excel relationships cannot traverse outside their package" ((Excel.partPath "xl/workbook.xml" "../../outside.xml").isError && (Excel.partPath "xl/workbook.xml" "worksheets/sheet1.xml") == .ok "xl/worksheets/sheet1.xml")
  IO.FS.withTempDir fun directory => do
    let dir ← IO.FS.realPath directory
    let csv := (dir / "quoted.csv").toString
    IO.FS.writeFile csv "name;value\r\n\"a,b\";12\r\n"
    installDocument (← readDocument csv)
    refresh
    check "Opening CSV remembers its delimiter and original filename" ((← csvDelimiter.get) == ';' && (← filePath.get) == csv)
    dispatch #["select","1","2"]
    dispatch #["type","17"]
    discard <| saveFile false
    check "Ordinary Save overwrites semicolon CSV without opening Save As" ((← IO.FS.readFile csv) == "name;value\r\na,b;17\r\n" && (← tk #["set","::saveDialogs"]) == "0")
    let before ← IO.FS.readBinFile csv
    IO.FS.writeFile csv "changed externally"
    let conflict ← try discard <| saveFile false; pure false catch _ => pure true
    check "CSV Save refuses externally changed files" (conflict && (← IO.FS.readFile csv) == "changed externally")
    IO.FS.writeBinFile csv before
    let raw := put (put (put (put (Sheet.blank 26000) 0 "2") 1 "=A1*3") 26 "'=SUM(A1:A2)") 27 "λ & <text>"
    let m : Phase2.Model := {book:=#[{name:="First",cells:=raw},{name:="Second",cells:=put (Sheet.blank 26000) 0 "=First!B1+1"}],active:=1}
    let m := {m with active:=0}
    let rect : Phase2.Rect := {top:=0,bottom:=0,left:=0,right:=1}
    let m := ["bold","italic","underline","strike","font:Courier New","size:18","textcolor:#123456","fillcolor:#ffeebb"].foldl (fun m f => Presentation.formatCells m rect f) m
    let m := Presentation.columnStyle m 0 146 "center"
    let st := Presentation.styleAt m.book[0]! 0
    check "Font and character formatting apply across the selected rectangle" (st.bold && st.italic && st.underline && st.strike && st.fontSize == 18 && st.fontFamily == "Courier New" && (Presentation.styleAt m.book[0]! 1).foreground == "#123456")
    -- #34: the second sheet compares half a day with a duration over 24 hours.
    let second := m.book[1]!
    let times := put (put (put (put second.cells 1 "0.5") 2 "=B1*24") 27 "1.25") 28 "=B2*24"
    let second := {second with cells:=times, styles:=#[{cell:=1,numberFormat:="h:mm"},{cell:=27,numberFormat:="[h]:mm:ss"}]}
    let timed := {m with book:=m.book.set! 1 second}
    check "Native JSON retains all new style fields" ((Phase2.decodeBook (Phase2.encodeBook timed.book 1)).toOption == some (timed.book,1))
    let oldJSON := (Phase2.encodeBook m.book 1).replace "\"italic\":true," ""
    check "Native files with missing optional style fields still decode" ((Phase2.decodeBook oldJSON).isOk)
    let xlsx := (dir / "book.xlsx").toString
    IO.FS.writeBinFile xlsx (← FileFormats.bytes timed xlsx ',' true)
    let (book,active) ← Excel.read xlsx
    check "XLSX retains multiple sheets and formula source" (book.size == 2 && active == 0 && book[0]!.cells[1]! == "=A1*3" && book[1]!.cells[0]! == "=First!B1+1")
    check "XLSX formulas recalculate after a round trip"
      (Phase2.cellDisplay book 1 0 == "7" &&
       Presentation.shown book 1 1 == "12:00" && Phase2.cellDisplay book 1 2 == "12" &&
       Presentation.shown book 1 27 == "30:00:00" && Phase2.cellDisplay book 1 28 == "30")
    check "XLSX preserves literal formula-looking text and Unicode" (book[0]!.cells[26]! == "'=SUM(A1:A2)" && book[0]!.cells[27]! == "λ & <text>")
    check "XLSX preserves fonts emphasis and RGB colors" (Presentation.styleAt book[0]! 0 == st)
    -- Bug 19 of 14 December 2026: LibreOffice writes General as a custom number format.
    let (general,_) ← Excel.read "SRC/fixtures/libreoffice/saved-by-libreoffice.xlsx"
    check "General numbers in an XLSX saved by LibreOffice stay General"
      (general.size == 3 && !general[0]!.styles.isEmpty && general[0]!.styles.all (fun s => s.numberFormat == "general"))
    check "XLSX retains column width and alignment" (book[0]!.columns[0]!.width == 146 && book[0]!.columns[0]!.alignment == "center")
    check "New XLSX files carry LeanCalc provenance" (← FileFormats.isOurs xlsx)
    let foreign := (dir / "foreign.xlsx").toString
    IO.FS.writeBinFile foreign (← FileFormats.bytes m foreign ',' false)
    installDocument (← readDocument foreign)
    refresh
    dispatch #["select","0","1"]
    dispatch #["type","9"]
    cmd #["set","::saveAnswer","no"]
    let old ← IO.FS.readBinFile foreign
    let accepted ← saveFile false
    check "Declining the foreign-file warning preserves the original XLSX" (!accepted && (← IO.FS.readBinFile foreign) == old)
    check "Foreign-file warning recommends a new filename and defaults to No" ((← tk #["dict","get",← tk #["lindex",← tk #["set","::saveMessages"],"end"],"-default"]) == "no")
    cmd #["set","::saveAnswer","yes"]
    let accepted ← saveFile false
    check "Confirmed foreign XLSX Save overwrites its original path" (accepted && (← filePath.get) == foreign && (← Excel.read foreign).1[0]!.cells[0]! == "9")
    check "Overwriting a foreign XLSX does not relabel its origin" (!(← FileFormats.isOurs foreign))
    let changed ← try discard <| finishSave foreign (some old) (some (← IO.FS.readBinFile foreign)) old; pure false catch _ => pure true
    check "The final post-conversion conflict check prevents replacement" (changed && (← Excel.read foreign).1[0]!.cells[0]! == "9")
    let tsv := (dir / "table.tsv").toString
    IO.FS.writeBinFile tsv (← FileFormats.bytes m tsv ',' true)
    check "TSV exports tab-separated displayed values" ((← IO.FS.readFile tsv).startsWith "2\t6\r\n")
    let ods := (dir / "styled.ods").toString
    IO.FS.writeBinFile ods (← FileFormats.bytes m ods ',' true)
    let b ← OpenDocument.read ods
    check "ODS round trips the expanded character styles" (Presentation.styleAt b[0]! 0 == st)
    let pdf ← FileFormats.pdf m
    IO.FS.createDirAll "tmp/file-formats"
    IO.FS.writeBinFile "tmp/file-formats/styled.pdf" pdf
    check "Direct PDF export produces a PDF document" ((String.fromUTF8? (pdf.extract 0 5)).getD "" == "%PDF-")
    -- A plain three-row sheet, for the independent check of where the row numbers are drawn.
    let plain : Phase2.Model := {book:=#[{name:="Plain",cells:=put (put (put (Sheet.blank 26000) 0 "alpha") 26 "beta") 52 "gamma"}]}
    IO.FS.writeBinFile "tmp/file-formats/plain.pdf" (← FileFormats.pdf plain)
    IO.FS.writeBinFile "tmp/file-formats/styled.xlsx" (← IO.FS.readBinFile xlsx)
    -- #40: the timestamp in B1 and the date in A1 must share an epoch
    -- through native Save As, adding a sheet, and XLSX export.
    let stamps := put (put (put (put (Sheet.blank 26000) 0 "43538") 1 "43538.75") 2 "=(B1-A1)*24") 3 "0"
    let dated : Phase2.Model := {book:=#[{
      date1904:=true,cells:=stamps,styles:=#[{cell:=0,numberFormat:="date"},
        {cell:=1,numberFormat:="h:mm"},{cell:=3,numberFormat:="date"}]}]}
    let dated ← unwrap (Phase2.addSheet dated "Next")
    let native ← unwrap (NativePersistence.encodeChecked dated.book dated.active)
    let (restored,tab) ← unwrap (NativePersistence.decodeBytes native)
    let path := "tmp/file-formats/date1904.xlsx"
    IO.FS.writeBinFile path (← Excel.bytes restored tab)
    let (reopened,_) ← Excel.read path
    unless reopened.all (·.date1904) && Presentation.shown reopened 0 0 == "2023-03-15" &&
        Presentation.shown reopened 0 1 == "18:00" && Presentation.shown reopened 0 3 == "1904-01-01" &&
        Phase2.cellDisplay reopened 0 2 == "18" do
      throw (IO.userError "The 1904 workbook lost its dates or elapsed hours.")
    if numbers then
      let path := (dir / "roundtrip.numbers").toString
      IO.FS.writeBinFile path (← FileFormats.bytes m path ',' true)
      let imported ← FileFormats.read path (← IO.FS.readBinFile path)
      check "Numbers conversion retains sheets and calculated values" (imported.book.size == 2 && Phase2.cellDisplay imported.book 0 1 == "6")
      check "New Numbers files carry LeanCalc provenance" (← FileFormats.isOurs path)
      IO.FS.writeBinFile "tmp/file-formats/styled.numbers" (← IO.FS.readBinFile path)
  model.set (singleModel (put (put emptySheet 0 "one") 1 "two"))
  selected.set 0
  selectionAnchor.set (some 1)
  refresh
  dispatch #["format","bold"]
  check "Formatting commands toggle the whole selected range uniformly" ((← model.get).book[0]!.styles.all (·.bold) && (← model.get).book[0]!.styles.size == 2)
  dispatch #["format","italic"]
  dispatch #["format","underline"]
  check "Italic and underline commands preserve bold and cell contents" ((Presentation.styleAt (← model.get).book[0]! 0).italic && (Presentation.styleAt (← model.get).book[0]! 1).underline && (← model.get).sheet[0]! == "one")
  dispatch #["undo"]
  check "Undo restores the preceding formatting in one step" (!(Presentation.styleAt (← model.get).book[0]! 0).underline && (Presentation.styleAt (← model.get).book[0]! 0).italic)
  dispatch #["redo"]
  check "Redo restores the cell formatting" ((Presentation.styleAt (← model.get).book[0]! 0).underline)
  let before ← model.get
  let bad ← try dispatch #["format","textcolor:javascript:bad"]; pure false catch _ => pure true
  check "Invalid formatting leaves the workbook untouched" (bad && (← model.get).book == before.book)
  let bad ← try dispatch #["format","size:1000"]; pure false catch _ => pure true
  check "Out-of-range font sizes cannot enter the workbook" (bad && (← model.get).book == before.book)
  dispatch #["format","clearformat"]
  check "Clear formatting retains cell contents" ((Presentation.styleAt (← model.get).book[0]! 0) == {cell:=0 : Phase2.CellStyle} && (← model.get).sheet[0]! == "one")
  IO.println s!"{← passed.get} file-format checks passed."

def persistenceTests : IO Unit := do
  setupPerformanceTest
  let simple : Phase2.Book := #[{name:="First",cells:=put (put emptySheet 0 "λ & <text>") 1 "=1/3"}]
  let styled : Phase2.Book := #[{name:="First",cells:=put (Sheet.blank 26000) 0 "=1/3",styles:=#[{cell:=0,bold:=true,italic:=true,underline:=true,fontFamily:="Courier New",foreground:="#123456"}],columns:=#[{column:=0,width:=146,alignment:="center"}]},{name:="Second",cells:=put emptySheet 0 "=First!A1"}]
  let objects := styled.set! 0 {styled[0]! with objects:=#[{kind:="name",title:="INPUT",first:=0,last:=0}]}
  for (label,book,active) in [("Native v2 checked save preserves Unicode and formulas",simple,0),("Native v3 checked save preserves styles dimensions and active tab",styled,1),("Native v4 checked save preserves workbook objects",objects,1)] do
    let bytes ← unwrap (NativePersistence.encodeChecked book active)
    let (restored,tab) ← unwrap (NativePersistence.decodeBytes bytes)
    check label (decide (NativePersistence.capture restored tab = NativePersistence.capture book active))
  check "Checked native encoding rejects an invalid active sheet" ((NativePersistence.encodeChecked simple 20).isError)
  check "Checked native encoding rejects an empty workbook" ((NativePersistence.encodeChecked #[] 0).isError)
  let hidden := simple.set! 0 {simple[0]! with cells:={simple[0]!.cells with entries:=simple[0]!.cells.entries.insert 50000 "must not disappear"}}
  check "Checked native encoding rejects data that the serializer would discard" ((NativePersistence.encodeChecked hidden 0).isError)
  check "Native byte decoder rejects malformed UTF-8" ((NativePersistence.decodeBytes ⟨#[255]⟩).isError)
  IO.FS.withTempDir fun directory => do
    let path := (directory / "checked.lcalc").toString
    let m : Phase2.Model := {book:=objects,active:=1}
    let bytes ← FileFormats.bytes m path ',' true
    atomicWrite path bytes
    let opened ← readDocument path
    check "Actual native file write and open recover every persisted field" (decide (NativePersistence.capture opened.book opened.active = NativePersistence.capture m.book m.active))
    let before ← IO.FS.readBinFile path
    let rejected ← try discard <| encodeThenSave {book:=hidden} path (some before) ',' true; pure false catch _ => pure true
    check "Failed round-trip verification leaves an existing file untouched" (rejected && (← IO.FS.readBinFile path) == before)
    let missing := (directory / "never-created.lcalc").toString
    let rejected ← try discard <| encodeThenSave {book:=hidden} missing none ',' true; pure false catch _ => pure true
    check "Failed round-trip verification cannot create a new file" (rejected && !(← (System.FilePath.mk missing).pathExists))
    let csv := (directory / "lossy.csv").toString
    let original : Phase2.Model := {book:=Phase2.singleBook (put emptySheet 0 "=1+1")}
    let opened ← FileFormats.read csv (← FileFormats.bytes original csv ',' true)
    check "CSV is a concrete counterexample to universal workbook recovery" (opened.book[0]!.cells[0]! == "2" && original.book[0]!.cells[0]! == "=1+1" && Phase2.cellDisplay opened.book 0 0 == Phase2.cellDisplay original.book 0 0)
  for name in ["Phase2-workbook","Features-gallery","Pivot-gallery","Math-gallery"] do
    let (book,active) ← unwrap (Phase2.decodeBook (← IO.FS.readFile ("SRC/examples/"++name++".lcalc")))
    let bytes ← unwrap (NativePersistence.encodeChecked book active)
    let (restored,tab) ← unwrap (NativePersistence.decodeBytes bytes)
    check ("Checked native round trip accepts the existing "++name++" gallery") (decide (NativePersistence.capture restored tab = NativePersistence.capture book active))
  IO.println s!"{← passed.get} checked-persistence checks passed."

def rangeShortcutTests : IO Unit := do
  setupPerformanceTest
  script "set ::testClipboard {}; proc clipboard {op args} {switch -- $op {clear {set ::testClipboard {}} append {append ::testClipboard [lindex $args end]} get {return $::testClipboard}}}; set ::answer no; proc tk_messageBox {args} {return $::answer}; proc calcPageRows {} {return 20}"
  let s := put (put emptySheet 0 "2") 1 "=A1+$A$1+A$1+$A1"
  let initial : Phase2.Model := {book:=#[{name:="Sheet1",cells:=s,styles:=#[{cell:=1,bold:=true,italic:=true}]}]}
  model.set initial; selected.set 1; refresh
  dispatch #["copy"]
  dispatch #["goto","D3:E4"]
  dispatch #["paste"]
  let pasted ← model.get
  check "Copying one formula fills every selected cell with adjusted mixed references" (pasted.sheet[55]! == "=C3+$A$1+C$1+$A3" && pasted.sheet[82]! == "=D4+$A$1+D$1+$A4" && pasted.sheet[56]! != "" && pasted.sheet[81]! != "")
  check "Repeated paste carries formatting across the entire destination" ((Phase2.rectangle 55 82).indices.all fun i => (Presentation.styleAt pasted.book[0]! i).bold && (Presentation.styleAt pasted.book[0]! i).italic)
  check "Range paste preserves the destination selection" ((← currentRect) == Phase2.rectangle 55 82)
  check "Range paste creates exactly one undo step" (pasted.undo.length == initial.undo.length+1)
  dispatch #["undo"]
  check "Undo restores all values and formatting before range paste" ((← model.get).book == initial.book)
  dispatch #["redo"]
  check "Redo restores the complete repeated paste" ((← model.get).book == pasted.book)
  let block := put (put (put (put emptySheet 0 "3") 1 "4") 26 "=A1") 27 "=B1"
  model.set {book:=#[{name:="Source",cells:=block,styles:=#[{cell:=0,bold:=true}]},{name:="Target",cells:=emptySheet,styles:=#[{cell:=109,italic:=true}]}]}
  selected.set 0; selectionAnchor.set none; refresh
  dispatch #["goto","A1:B2"]; dispatch #["copy"]; dispatch #["sheet","1"]
  dispatch #["goto","E5:H8"]; dispatch #["paste"]
  let m ← model.get
  check "A two-by-two clipboard tiles a four-by-four selection across sheets" (m.sheet[108]! == "3" && m.sheet[111]! == "4" && m.sheet[135]! == "=F5" && m.sheet[189]! == "=H7")
  check "Tiled paste clears old destination styles where the source is unformatted" (!(Presentation.styleAt m.book[1]! 109).italic && (Presentation.styleAt m.book[1]! 162).bold)
  dispatch #["goto","J1:L3"]
  let before ← model.get
  let rejected ← try dispatch #["paste"]; pure false catch _ => pure true
  check "Mismatched selection dimensions reject paste without changing book or history" (rejected && (← model.get).book == before.book && (← model.get).undo.length == before.undo.length)
  dispatch #["goto","Z100"]
  let rejected ← try dispatch #["paste"]; pure false catch _ => pure true
  check "Oversized paste at the sheet edge is rejected atomically" (rejected && (← model.get).book == before.book)
  let table := #[#["=Z1","=$Z$1"]]
  let m ← unwrap (Phase2.pasteSelection (singleModel emptySheet) (Phase2.rectangle 0 3) table (some (0,24)))
  check "Leftward repeated paste adjusts references once without spurious boundary errors" (m.sheet[0]! == "=B1" && m.sheet[2]! == "=D1" && m.sheet[3]! == "=$Z$1")
  cmd #["set","::testClipboard","external"]
  dispatch #["goto","A1:B3"]; dispatch #["paste"]
  let external ← model.get
  check "External paste writes all six destination cells" ((Phase2.rectangle 0 53).indices.all fun i => external.sheet[i]! == "external")
  dispatch #["goto","A1"]; dispatch #["cut"]; dispatch #["goto","C1:D2"]; dispatch #["paste"]
  check "Cut moves the original block once even into a larger selection" ((← model.get).sheet[0]! == "" && (← model.get).sheet[2]! == "external" && (← model.get).sheet[3]! == "")
  dispatch #["goto","J10:K11"]; dispatch #["type","=A1+$B$2"]; dispatch #["fillentry"]
  check "Command-Return fills the selected range from the edited cell with relative adjustment" ((← model.get).sheet[243]! == "=#REF!+$B$2" && (← model.get).sheet[270]! == "=A1+$B$2")
  let data := put (put (put emptySheet 0 "1") 26 "2") 104 "5"
  check "Data-edge navigation stops at the end of a contiguous block" (jumpCell data 0 "down" == 26)
  check "Data-edge navigation crosses gaps to the next occupied cell" (jumpCell data 26 "down" == 104 && jumpCell data 104 "up" == 26)
  check "Data-edge navigation stops at sheet boundaries" (jumpCell emptySheet 0 "left" == 0 && jumpCell emptySheet 0 "down" == 2574)
  dispatch #["goto","B2:C4"]; dispatch #["selectrow"]
  check "Select row includes all columns of every selected row" ((← currentRect) == Phase2.rectangle 26 103)
  dispatch #["goto","B2:C4"]; dispatch #["selectcolumn"]
  check "Select column includes all rows of every selected column" ((← currentRect) == Phase2.rectangle 1 2576)
  dispatch #["selectall"]
  check "Select all covers the whole current sheet" ((← currentRect) == Phase2.rectangle 0 2599)
  dispatch #["goto","A1"]; dispatch #["jump","pagedown"]
  check "Page navigation uses the visible page size" ((← selected.get) == 520)
  dispatch #["quicksheet"]
  check "New-sheet shortcut adds and activates a uniquely named sheet" ((← model.get).book.size == 3 && (← model.get).active == 2)
  dispatch #["prevsheet"]; dispatch #["nextsheet"]
  check "Sheet shortcuts switch without wrapping past workbook boundaries" ((← model.get).active == 2)
  script "set ::wmActions {}; proc wm {args} {lappend ::wmActions $args}; set ::answer cancel"
  dispatch #["type","unsaved"]; dispatch #["close"]
  check "Cancelling Close keeps the workbook and its pending edit" ((← model.get).sheet[0]! == "unsaved" && !(← tk #["set","::wmActions"]).contains 'w')
  cmd #["set","::answer","no"]; dispatch #["close"]
  check "Confirmed Close clears the document and withdraws its window" ((← filePath.get) == "" && (← model.get).sheet[0]! == "" && (← tk #["lindex",← tk #["set","::wmActions"],"end"]) == "withdraw .")
  dispatch #["new"]
  check "New reopens a window after Close" ((← tk #["lindex",← tk #["set","::wmActions"],"end"]) == "deiconify .")
  -- Run the actual Tcl binding installer and router with only widget primitives
  -- replaced. This checks the keyboard-to-command wiring without a desktop.
  script "namespace eval ::tk::mac {}; array set ::bindings {}; proc bind {w key handler} {set ::bindings($w,$key) $handler}; foreach menu {file edit format data} {interp alias {} .menu.$menu {} noop}; proc winfo {op w} {if {$op eq {toplevel}} {return .}; if {$op eq {class}} {return Entry}}; proc event {args} {set ::lastEvent $args}; set ::lastEvent {}"
  script shortcutsScript
  -- No window here: the unsaved-changes question is answered "Don't Save" (its first button).
  script "proc calcChoose {message detail default cancel args} {return 0}"
  cmd #["calcSetupShortcuts"]
  check "Open Close Save and Redo shortcuts are installed on the grid" ((← tk #["set","::bindings(.grid,<Command-o>)"]) == "if {[calcShortcut %W open]} {break}" && (← tk #["set","::bindings(.grid,<Command-w>)"]) == "if {[calcShortcut %W close]} {break}" && (← tk #["set","::bindings(.grid,<Command-y>)"]) == "if {[calcShortcut %W redo]} {break}")
  selected.set 0; selectionAnchor.set none; model.set (singleModel (put emptySheet 0 "=SUM(B1:C1)")); refresh
  script "calcShortcut .grid.editor copy"
  check "Copy from the nonediting cell overlay retains the cell formula and its origin" ((← cellClipboard.get).any (fun c => c.table == #[#["=SUM(B1:C1)"]] && c.rect.top == 0))
  cmd #["set","::calcEditing","1"]; script "calcShortcut .grid.editor paste"
  check "Paste while editing is routed to the text widget" ((← tk #["set","::lastEvent"]) == "generate .grid.editor <<Paste>>")
  script "calcShortcut .formula copy"
  check "Formula-bar Copy retains normal text-selection semantics" ((← tk #["set","::lastEvent"]) == "generate .formula <<Copy>>")
  check "Control-U edits while Command-U underlines on Mac" ((← tk #["set","::bindings(.formula,<Control-u>)"]) == "if {[calcShortcut %W begin]} {break}" && (← tk #["set","::bindings(.grid,<Command-u>)"]) == "if {[calcShortcut %W format underline]} {break}")
  IO.FS.withTempDir fun dir => do
    let path := (dir / "shortcut.csv").toString
    IO.FS.writeFile path "one;two\r\n"
    cmd #["set","::shortcutOpenPath",path]
    script "proc tk_getOpenFile {args} {return $::shortcutOpenPath}; proc raise {args} {}; set ::calcEditing 0; catch {eval [string map {%W .grid} $::bindings(.grid,<Command-o>)]}"
    check "Executing the actual Command-O binding opens the chosen document" ((← model.get).sheet[0]! == "one" && (← model.get).sheet[1]! == "two" && (← csvDelimiter.get) == ';')
    dispatch #["type","changed"]
    script "catch {eval [string map {%W .grid.editor} $::bindings(.grid.editor,<Command-s>)]}"
    check "Executing Command-S while editing saves to the opened file" ((← IO.FS.readFile path) == "changed;two\r\n")
    script "catch {eval [string map {%W .grid} $::bindings(.grid,<Command-w>)]}"
    check "Executing the actual Command-W binding closes the document" ((← filePath.get) == "" && (← tk #["lindex",← tk #["set","::wmActions"],"end"]) == "withdraw .")
  IO.println s!"{← passed.get} range-and-shortcut checks passed."

def screenshotRoundtripTests : IO Unit := do
  setupPerformanceTest
  script "proc tk_messageBox {args} {return yes}"
  let mut cells := emptySheet
  for row in [1:6] do cells := put cells (row*26) (toString row)
  cells := put cells (6*26) "=SUM(A2:A6)"
  cells := put cells (3*26+1) "=COS(A6)"
  for row in [4:8] do cells := put cells (row*26+1) ("=SQRT(B"++toString row++")")
  let originalBook : Phase2.Book := #[{name:="Table",cells:=cells,styles:=#[{cell:=156,bold:=true}],columns:=#[{column:=0,width:=105},{column:=1,width:=146,alignment:="e"}]}]
  let dir : System.FilePath := "tmp/range-shortcuts"
  IO.FS.createDirAll dir
  let path := (← IO.FS.realPath (dir / "screenshot-table.xlsx").parent.get!).toString ++ "/screenshot-table.xlsx"
  model.set {book:=originalBook}; saved.set #[]; selected.set 0; selectionAnchor.set none; filePath.set path; original.set (← readOptional path); refresh
  discard <| saveFile false
  let opened ← readDocument path
  check "Screenshot reconstruction retains all cell addresses and formula sources through XLSX Save and Open" (opened.book[0]!.cells.entries.toList == cells.entries.toList)
  check "Screenshot reconstruction retains the sum and every chained mathematical result" (cells.entries.toList.all fun (i,_) => Phase2.cellDisplay originalBook 0 i == Phase2.cellDisplay opened.book 0 i)
  check "Screenshot reconstruction retains bold total and column dimensions" ((Presentation.styleAt opened.book[0]! 156).bold && opened.book[0]!.columns == originalBook[0]!.columns)
  installDocument opened; refresh
  check "Reloading XLSX updates the grid with all original table values" ((← tk #["lindex",← tk #["set","::testRows(6)"],"0"]) == "15" && (← tk #["lindex",← tk #["set","::testRows(7)"],"1"]) == Phase2.cellDisplay originalBook 0 183)
  discard <| saveFile false
  let twice ← readDocument path
  check "A second XLSX Save and Open does not alter the reconstructed table" (twice.book[0]!.cells.entries.toList == cells.entries.toList && twice.book[0]!.styles == opened.book[0]!.styles)
  IO.FS.writeBinFile (dir / "screenshot-table.lcalc") (← FileFormats.bytes {book:=originalBook} "table.lcalc" ',' true)
  IO.println s!"{← passed.get} screenshot-roundtrip checks passed."

def main (args : List String) : IO UInt32 := do
  try
    if args == ["--device-policy"] then
      IO.println DevicePolicy.json.compress
      return 0
    if args.contains "--version" || args.contains "--help" then
      let system := if System.Platform.isOSX then "macOS" else if System.Platform.isWindows then "Windows" else "Linux"
      IO.println <| "LeanCalc " ++ releaseName ++ " | Lean -> C -> native " ++ system ++ "\nUsage: LeanCalc [spreadsheet] | --inspect-file path | --file-formats-test [--with-numbers] | --math-test | --stage3-test | --ods-test | --stage3-benchmark | --save-tabs-test | --self-test | --formula-picking-test | --phase2-self-test | --phase2-interaction-test | --interaction-self-test | --performance-self-test | --navigation-benchmark | --gui-self-test | --gui-render-benchmark"
      return 0
    if args.contains "--grid-layout-test" then gridLayoutTests; return 0
    if args.contains "--screenshot-roundtrip-test" then screenshotRoundtripTests; return 0
    if args.contains "--range-shortcuts-test" then rangeShortcutTests; return 0
    if args.contains "--persistence-test" then persistenceTests; return 0
    if args.contains "--file-formats-test" then fileFormatTests (args.contains "--with-numbers"); return 0
    if args.contains "--document-open-test" then documentOpenTests; return 0
    if args.contains "--phase2-interaction-test" then phase2InteractionTests; return 0
    if args.contains "--stage3-interaction-test" then stage3InteractionTests; return 0
    if args.contains "--ods-test" then InterchangeTests.run; return 0
    if args.contains "--stage3-benchmark" then InterchangeTests.benchmark; return 0
    if args.contains "--stage3-test" then Stage3Tests.run; return 0
    if args.head? == some "--inspect-file" && args.length == 2 then
      let opened ← FileFormats.read args[1]! (← IO.FS.readBinFile args[1]!)
      let values := Incremental.forValues opened.book
      let sheets := opened.book.mapIdx fun si s => Json.mkObj [("name",toJson s.name),("styles",toJson s.styles),("cells",toJson (s.cells.entries.toList.map fun (i,v) => (address i,v,Phase2.cellDisplay values si i)))]
      IO.println (toJson sheets).pretty
      return 0
    if args.head? == some "--ods-inspect" && args.length == 2 then
      let book ← OpenDocument.read args[1]!
      let values := Incremental.forValues book
      let sheets := book.mapIdx fun si s => Json.mkObj [("name",toJson s.name),("cells",toJson (s.cells.entries.toList.map fun (i,_) => (address i,Phase2.cellDisplay values si i)))]
      IO.println (toJson sheets).pretty
      return 0
    if args.contains "--features-interaction-test" then featureInteractionTests; return 0
    if args.contains "--features-test" then FeatureTests.run; return 0
    if args.contains "--math-test" then AdvancedTests.run; return 0
    if args.contains "--save-tabs-test" then saveTabsTests; return 0
    if args.contains "--formula-picking-test" then formulaPickingTests; return 0
    if args.contains "--phase2-self-test" then Phase2Tests.run; return 0
    if args.contains "--self-test" then selfTests; return 0
    if args.contains "--navigation-benchmark" then navigationBenchmark; return 0
    if args.contains "--performance-self-test" then performanceTests; return 0
    if args.contains "--interaction-self-test" then interactionTests; return 0
    if args.contains "--gui-self-test" then guiTests; return 0
    if args.contains "--gui-render-benchmark" then guiRenderBenchmark; return 0
    if args.length > 1 then throw <| IO.userError "Open one spreadsheet at a time."
    if let some a := args.head? then
      if a.startsWith "--" then throw <| IO.userError s!"Unknown option {a}. Run LeanCalc --help for the options."
    tkInit true
    windowSizeFile.set (← windowSizeLocation)
    -- The window is built first; a file named on the command line is then opened as
    -- File > Open opens it, so a file that cannot be opened leaves a usable window and
    -- a message saying why.
    submit realTools (some (.start none))
    if let some path := args.head? then submit realTools (some (.openDocuments #[path]))
    tkLoop
    return 0
  catch e => IO.eprintln (toString e); return 1
