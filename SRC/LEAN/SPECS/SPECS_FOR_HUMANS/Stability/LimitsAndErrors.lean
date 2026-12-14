import CODE.Command

/-!
# Stability: bounds, budgets and reported errors

These are local bounds and error-handling guarantees, not a proof that the whole app never crashes. Native libraries, allocation failure and operating-system behavior remain outside the model.

These are user-facing promises, subject to the premises in each statement.
Their proofs live in PROOFS; supporting specs are kept in SECONDARY_SPECS.
-/

-- Named premises make contracts readable even when their proof terms are unused.
set_option linter.unusedVariables false
namespace LeanCalcSpec

/--PRIMARY SPEC
LeanCalc limits how deeply nested and how long a calculation may be. When either limit is
used up, the calculation stops and reports #LIMIT! instead of continuing.
-/
def exhausted_limits_report_limit_error : Prop :=
  (∀ (b : Phase2.Book) (seen : List (Nat × Nat)) (si i budget : Nat),
      (Phase2.eval 0 b seen si i).run budget = .error "#LIMIT!") ∧
  (∀ (b : Phase2.Book) (seen : List (Nat × Nat)) (si budget : Nat)
      (e : Phase2.Expr),
      (Phase2.evalExpr 0 b seen si e).run budget = .error "#LIMIT!") ∧
  (∀ (fuel : Nat) (b : Phase2.Book) (seen : List (Nat × Nat))
      (si : Nat) (e : Phase2.Expr),
      (Phase2.evalExpr fuel b seen si e).run 0 = .error "#LIMIT!") ∧
  (tick.run 0 = .error "#LIMIT!")

/--PRIMARY SPEC
If a calculation comes back to a cell it is already in the middle of calculating, it
reports #CYCLE! (the cell depends on itself, directly or through other cells), provided
the calculation limits have not already run out.
-/
def circular_reference_reports_cycle : Prop :=
  ∀ (fuel budget si i : Nat) (b : Phase2.Book)
    (seen : List (Nat × Nat)) (hs : si < b.size) (hi : i < b[si]!.cells.size)
    (h : (si,i) ∈ seen),
    (Phase2.eval (fuel+1) b seen si i).run (budget+1) = .error "#CYCLE!"

/--PRIMARY SPEC
If LeanCalc is asked to calculate a cell position that does not exist (a sheet number past
the last sheet, or a cell past the end of its sheet), the result is #REF! (invalid cell
reference), provided the calculation limits have not already run out. This is about cell
positions inside the app; it does not cover how a reference typed in a formula is looked
up.
-/
def nonexistent_cell_reports_ref_error : Prop :=
  (∀ (fuel budget si i : Nat) (b : Phase2.Book)
      (seen : List (Nat × Nat)) (h : b.size ≤ si),
      (Phase2.eval (fuel+1) b seen si i).run (budget+1) = .error "#REF!") ∧
  (∀ (fuel budget si i : Nat) (b : Phase2.Book)
      (seen : List (Nat × Nat)) (h : b[si]!.cells.size ≤ i),
      (Phase2.eval (fuel+1) b seen si i).run (budget+1) = .error "#REF!")

/--PRIMARY SPEC
Dividing by zero reports #DIV/0! when both sides have successfully calculated as numbers.
MOD and QUOTIENT also report #DIV/0! for a zero second number, as does raising zero to a
negative power, such as 0^-1. #DIV/0! means division by zero.
-/
def division_zero_errors : Prop :=
  (∀ (fuel n k l : Nat) (b : Phase2.Book)
      (seen : List (Nat × Nat)) (si : Nat) (a c : Phase2.Expr) (x : Rat)
      (ha : (Phase2.evalExpr fuel b seen si a).run n = .ok (.number x,k))
      (hc : (Phase2.evalExpr fuel b seen si c).run k = .ok (.number 0,l)),
      (Phase2.evalExpr (fuel+1) b seen si (.bin "/" a c)).run (n+1) = .error "#DIV/0!") ∧
  (∀ (x : Rat),
      MathFunctions.apply "MOD" [x,0] = .error "#DIV/0!") ∧
  (∀ (x : Rat),
      MathFunctions.apply "QUOTIENT" [x,0] = .error "#DIV/0!") ∧
  (∀ (y : Rat) (h : y < 0),
      MathFunctions.power 0 y = .error "#DIV/0!")

/--PRIMARY SPEC
ABS requires one number and MOD requires two. Supplying any other number of numeric inputs
reports #VALUE! (invalid input).
-/
def abs_and_mod_reject_wrong_input_count : Prop :=
  (∀ (xs : List Rat) (h : xs.length ≠ 1),
      MathFunctions.apply "ABS" xs = .error "#VALUE!") ∧
  (∀ (xs : List Rat) (h : xs.length ≠ 2),
      MathFunctions.apply "MOD" xs = .error "#VALUE!")

/--PRIMARY SPEC
ROUND reports #NUM! (invalid number) if the number of decimal places asked for, ignoring
any fraction, is more than 100 or less than -100. For example, 100.9 counts as 100 and is
allowed.
-/
def round_rejects_over_100_places : Prop :=
  ∀ (x digits : Rat) (h : (MathFunctions.truncQ digits).natAbs > 100),
    MathFunctions.apply "ROUND" [x,digits] = .error "#NUM!"

/--PRIMARY SPEC
FACT, which multiplies the whole numbers from 1 up to a chosen number, reports #NUM!
(invalid number) for an input below 0 or above 170.
-/
def fact_rejects_out_of_range_input : Prop :=
  ∀ (x : Rat) (h : x < 0 ∨ 170 < x),
    MathFunctions.apply "FACT" [x] = .error "#NUM!"

/--PRIMARY SPEC
LOG with two numbers asks what power of the second number (the base) gives the first. It
reports #NUM! (invalid number) if either number is zero or negative, or if the base is 1.
-/
def log_rejects_invalid_inputs : Prop :=
  ∀ (x base : Rat) (h : x ≤ 0 ∨ base ≤ 0 ∨ base = 1),
    MathFunctions.apply "LOG" [x,base] = .error "#NUM!"

/--PRIMARY SPEC
VAR.S, which measures how spread out a sample’s numbers are, reports #DIV/0! if given
fewer than two numbers.
-/
def sample_variance_too_small : Prop :=
  ∀ (xs : List Rat) (h : xs.length ≤ 1),
    MathFunctions.apply "VAR.S" xs = .error "#DIV/0!"

/--PRIMARY SPEC
Moving one cell at a time (up, down, left, right, next or previous) from a cell inside the
sheet always lands on a cell inside the sheet. This assumes the sheet is made of complete
26-column rows. Jumping with the mouse, Go To or Cmd-arrow is not covered.
-/
def single_step_moves_stay_inside_sheet : Prop :=
  ∀ (i size : Nat) (direction : String)
    (hi : i < size) (hrows : size % 26 = 0),
    moveCell i direction size < size

/--PRIMARY SPEC
After a change to the workbook, Undo stores at most 100 earlier workbook states.
-/
def undo_keeps_at_most_100_states : Prop :=
  ∀ (m : Phase2.Model) (b : Phase2.Book) (active : Nat)
    (h : (b == m.book) = false),
    (Phase2.updateBook m b active).undo.length ≤ 100

/--PRIMARY SPEC
If LeanCalc refuses a command, for example a paste that does not fit or a file that cannot
be opened, everything it remembers stays exactly as it was: the workbook, the Undo history,
the selection, the file location and the unsaved-changes mark. All it does is show the
message. This holds for every command, whether it is refused at once or after a question
such as a file window. Anything already written to disk earlier in the same command is
not undone.
-/
def refused_command_changes_nothing : Prop :=
  (∀ (state : State) (command : _root_.Command) (message : String)
      (idle : state.pending = none)
      (refused : (applyCommand command).run {state := state, answers := #[]} =
        .error (.error message)),
      step state (.command command) = (state, #[reportError message])) ∧
  (∀ (state : State) (waiting : Pending) (answer : Answer) (message : String)
      (asked : state.pending = some waiting)
      (refused : (applyCommand waiting.command).run
        {state := {state with pending := none}, answers := waiting.answers.push answer} =
        .error (.error message)),
      step state (.answer answer) = ({state with pending := none}, #[reportError message]))

/--PRIMARY SPEC
While a command is waiting for an answer from outside, such as a name chosen in a file
window, nothing LeanCalc remembers changes except its note of the question it is waiting
on. A command therefore changes the workbook once, when it finishes, and never halfway.
-/
def waiting_command_changes_nothing : Prop :=
  ∀ (state : State) (command : _root_.Command) (answers : Array Answer)
    (told : Array Effect) (question : Effect)
    (waits : (applyCommand command).run
      {state := {state with pending := none}, answers := answers} =
      .error (.need told question)),
    (advance state command answers).1 = {state with pending := some {command, answers}}

/--PRIMARY SPEC
An entry that is too long is refused whole, never shortened. If the text you typed into
a cell is over 4,096 characters, the command that would store it is refused with a
message. If anything you paste has a cell over 4,096 characters, the whole paste is
refused. (By `refused_command_changes_nothing`, a refused command changes nothing.)
-/
def overlong_entry_is_refused_not_cut : Prop :=
  (∀ (turn : Turn) (typed : String)
      (next : turn.answers[turn.used]? = some (.text typed))
      (tooLong : typed.length > 4096),
      commit turn = .error (.error "Cells allow at most 4096 characters and no NUL.")) ∧
  (∀ (model : Phase2.Model) (destination : Nat) (table : Phase2.Table)
      (origin : Option (Nat × Nat))
      (tooLong : (table.any fun row => row.any fun text => decide (text.length > 4096)) = true),
      ∃ message, Phase2.pasteTable model destination table origin = .error message)

/-- Vocabulary for the next promise: a change either left the workbook exactly as it
was, or produced one that passes LeanCalc's complete validity check (1 to 32 sheets,
distinct valid sheet names, valid objects, formats and validation rules). -/
def StaysValid (before after : Phase2.Model) : Prop :=
  after.book = before.book ∨ Phase2.validateBook after.book = .ok ()

/--PRIMARY SPEC
Twelve kinds of change always leave a workbook that passes LeanCalc's complete
validity check, or else are refused: paste (two forms), cut-and-paste move, CSV import,
sort, renaming and deleting a sheet, adding and removing an object, creating and
refreshing a pivot table, and importing functions. Not covered: typing into a cell,
clearing, formatting, fill, adding a sheet, and inserting or deleting rows and columns.
-/
def checked_changes_leave_a_valid_workbook : Prop :=
  (∀ m m' d t o, Phase2.pasteTable m d t o = .ok m' → StaysValid m m') ∧
  (∀ m m' r t o, Phase2.pasteSelection m r t o = .ok m' → StaysValid m m') ∧
  (∀ m m' s r d, Phase2.moveRect m s r d = .ok m' → StaysValid m m') ∧
  (∀ m m' t d, Phase2.importCSV m t d = .ok m' → StaysValid m m') ∧
  (∀ m m' r c d, Presentation.sortRows m r c d = .ok m' → StaysValid m m') ∧
  (∀ m m' n, Phase2.renameSheet m n = .ok m' → StaysValid m m') ∧
  (∀ m m', Phase2.deleteSheet m = .ok m' → StaysValid m m') ∧
  (∀ m m' o, Features.addObject m o = .ok m' → StaysValid m m') ∧
  (∀ m m' i, Features.removeObject m i = .ok m' → StaysValid m m') ∧
  (∀ m m' n r g v a, Features.createPivot m n r g v a = .ok m' → StaysValid m m') ∧
  (∀ m m', Features.refreshPivot m = .ok m' → StaysValid m m') ∧
  (∀ m m' t, Features.importFunctions m t = .ok m' → StaysValid m m')

/--PRIMARY SPEC
A save that fails or is cancelled is not recorded as saved. If writing the file fails,
the step that would record the save is refused with the failure message before it
records anything. If you cancel the Save window, the save step ends having changed
nothing. (By `refused_command_changes_nothing`, a refused command changes nothing, so
the unsaved-changes mark stays.)
-/
def failed_or_cancelled_save_is_not_recorded : Prop :=
  (∀ (turn : Turn) (path : String) (expected observed : Option ByteArray) (bytes : ByteArray)
      (message : String)
      (unchangedOnDisk : (observed != expected) = false)
      (writeFailed : turn.answers[turn.used]? = some (.failed message)),
      finishSave path expected observed bytes turn = .error (.error message)) ∧
  (∀ (turn : Turn) (old : String), saveToPath old "" turn = .ok (false, turn))

/-- Vocabulary for the next promise: the workbook passes LeanCalc's complete validity
check, and so does every earlier version kept for Undo and Redo. -/
def SoundWorkbook (m : Phase2.Model) : Prop :=
  Phase2.validateBook m.book = .ok () ∧
  (∀ s ∈ m.undo, Phase2.validateBook s.book = .ok ()) ∧
  (∀ s ∈ m.redo, Phase2.validateBook s.book = .ok ())

/-- Vocabulary for the next promise: the commands it does not cover. The first line is
the commands that replace the whole workbook. The second is the commands whose last step
is not followed by the validity check: adding a sheet, Fill, Paste (which carries
formatting across after its check) and enlarging the sheet. -/
def NotCoveredByValidityPromise : _root_.Command → Prop
  | .newWorkbook | .close | .openDialog | .openDocuments _ | .importODS | .start _ => True
  | .addSheet _ | .quickSheet | .fill _ | .paste | .expand => True
  | _ => False

/--PRIMARY SPEC
The workbook stays valid. If the workbook and every version kept for Undo and Redo pass
LeanCalc's complete validity check (1 to 32 sheets with distinct valid names; valid
objects, formats, column settings and validation rules), then they still do after any
command, whatever you type and whatever answers the command receives. Eleven commands
are not covered: New, Open, Import ODS, Close and starting the app, which replace the
workbook, and Add Sheet, Fill, Paste and enlarging the sheet, whose last step is not
followed by the check.
-/
def checked_commands_keep_the_workbook_valid : Prop :=
  ∀ (state : State) (command : _root_.Command) (answers : Array Answer)
    (covered : ¬ NotCoveredByValidityPromise command)
    (valid : SoundWorkbook state.workbook),
    SoundWorkbook (advance state command answers).1.workbook

end LeanCalcSpec
