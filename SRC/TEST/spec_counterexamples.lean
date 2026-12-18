import CODE.Command
open Phase2

/-!
# Counterexamples to desired specs, and the checks that found them

Each `#guard` below is a small test that Lean evaluates when this file is
checked. They record cases in which a desired spec from the notes (section
"High-level specifications") does not hold as it is worded, so the spec cannot be proved
without changing its wording or the app's behaviour.

Run with:  lake env lean SRC/TEST/spec_counterexamples.lean
The file is correct when that command prints nothing.

The harness drives the engine's own `step` function. It answers the question
"what is in the entry box?" with the text being typed, or with the cell's
current contents when nothing is being typed, and answers every other window
question with the empty text, which is what cancelling a dialog sends.
-/


/-- Pure test harness: carry out one command, answering every question. -/
def answerFor (state : State) (draft : Option String) (other : String) : Effect → Answer
  | .window args =>
    if args == #["set","::calcDraft"] then
      .text (draft.getD (state.workbook.sheet[state.selection.cell]!))
    else .text other
  | _ => .missing

def runWith (fuel : Nat) (state : State) (draft : Option String) (other : String) (request : Request) :
    State × Array Action :=
  match fuel with
  | 0 => (state, #[])
  | fuel+1 =>
    let (next, actions) := step state request
    match actions.back? with
    | some (.ask effect) =>
      let (final, more) := runWith fuel next draft other (.answer (answerFor state draft other effect))
      (final, actions ++ more)
    | _ => (next, actions)

def run (state : State) (c : Command) (other : String := "") : State := (runWith 50 state none other (.command c)).1
/-- Select a block directly (anchor to cell). -/
def at_ (state : State) (row col : Nat) : State := {state with selection := {cell := row*26+col}}
def block (state : State) (r1 c1 r2 c2 : Nat) : State := {state with selection := {cell := r2*26+c2, anchor := some (r1*26+c1)}}
def typeIn (state : State) (row col : Nat) (text : String) : State :=
  (runWith 50 (at_ state row col) (some text) "" (.command .applyEdit)).1
def typing (state : State) (text : String) (c : Command) (other : String := "") : State :=
  (runWith 50 state (some text) other (.command c)).1
def shown (state : State) (row col : Nat) : String := cellDisplay state.workbook.book state.workbook.active (row*26+col)
def raw (state : State) (row col : Nat) : String := state.workbook.sheet[row*26+col]!
def valid (state : State) : Bool := (validateBook state.workbook.book).isOk

def workbook (cells : List (Nat × Nat × String)) : State := cells.foldl (fun s (r,c,t) => typeIn s r c t) {}
def csvRoundTrip (t : Table) : Except String Table := parseDelimited (encodeDelimited t ',') ',' 1000

/-! ## C22 "A CSV file keeps every field"

False as worded in two cases. The reader drops a byte-order mark (U+FEFF) at the
very start of the text, so a first cell that begins with that character comes
back without it. A table with no rows comes back as one empty cell. -/
#guard (csvRoundTrip #[#["\uFEFFa", "b"]]).toOption == some #[#["a", "b"]]
#guard (csvRoundTrip #[]).toOption == some #[#[""]]
-- Ordinary awkward fields do survive.
#guard (csvRoundTrip #[#["a,b", "say \"hi\"", "two\r\nlines", "é😀"], #["", "=1+1", "'x", " lead"]]).toOption
  == some #[#["a,b", "say \"hi\"", "two\r\nlines", "é😀"], #["", "=1+1", "'x", " lead"]]

/-! ## S8 "Any action that changes the workbook adds exactly one Undo step"

False as worded when text is still being typed. The typed text is stored first,
as its own Undo step, and then the command acts: two steps for one action. -/
def beforeSort : State := block (workbook [(0,0,"5"), (1,0,"7")]) 0 0 1 0
def afterSort : State := typing beforeSort "9" (.sort true)
#guard beforeSort.workbook.undo.length == 2
#guard afterSort.workbook.undo.length == 4
#guard (raw afterSort 0 0, raw afterSort 1 0) == ("9", "5")

/-! ## P12 "Cancelling a Save, Open or Export window leaves the workbook exactly as it was"

False as worded when text is still being typed: Export and Save As store the
typed text before they show their window, so cancelling the window does not
take that back. (One Undo does.) -/
def typingThenCancelledExport : State := typing (at_ (workbook [(0,0,"5")]) 2 2) "typed" (.exportCSV ',')
def typingThenCancelledSaveAs : State := typing (at_ (workbook [(0,0,"5")]) 2 2) "typed" .saveAs
#guard raw typingThenCancelledExport 2 2 == "typed"
#guard raw typingThenCancelledSaveAs 2 2 == "typed"

/-! ## S6 "The workbook is always in a valid state"

Was false until 12 December 2026 for one command the menus never send: an Align
command carrying a made-up alignment was stored, leaving a workbook that the
app's own validity check rejects. The command is now refused. -/
def afterBogusAlign : State := run (workbook [(0,0,"5")]) (.align "bogus")
#guard valid afterBogusAlign
#guard afterBogusAlign.workbook.undo.length == 1
-- The three alignments the menus do send are still accepted.
#guard ["w", "center", "e"].all fun a =>
  let s := run (workbook [(0,0,"5")]) (.align a)
  valid s && s.workbook.book[0]!.columns.map (·.alignment) == #[a]
