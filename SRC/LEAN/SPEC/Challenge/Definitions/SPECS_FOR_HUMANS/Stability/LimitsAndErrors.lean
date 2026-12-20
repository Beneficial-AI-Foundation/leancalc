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
When a calculation reaches its limit on nesting or on steps, its next step reports #LIMIT!
instead of going on. Nesting grows with each formula part inside another and each cell
that refers on to another cell.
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
Unless its limits have already run out, when a calculation comes back to a cell it is
still working out, that step reports #CYCLE!. That cell depends on itself, directly or
through other cells.
-/
def circular_reference_reports_cycle : Prop :=
  ∀ (fuel budget si i : Nat) (b : Phase2.Book)
    (seen : List (Nat × Nat)) (hs : si < b.size) (hi : i < b[si]!.cells.size)
    (h : (si,i) ∈ seen),
    (Phase2.eval (fuel+1) b seen si i).run (budget+1) = .error "#CYCLE!"

/--PRIMARY SPEC
Unless its limits have already run out, a calculation step that asks for a cell that does
not exist reports #REF!. Either its sheet is missing or the cell lies past the end of its
sheet. This is about LeanCalc's own cell positions, not about how a reference typed in a
formula is looked up.
-/
def nonexistent_cell_reports_ref_error : Prop :=
  (∀ (fuel budget si i : Nat) (b : Phase2.Book)
      (seen : List (Nat × Nat)) (h : b.size ≤ si),
      (Phase2.eval (fuel+1) b seen si i).run (budget+1) = .error "#REF!") ∧
  (∀ (fuel budget si i : Nat) (b : Phase2.Book)
      (seen : List (Nat × Nat)) (h : b[si]!.cells.size ≤ i),
      (Phase2.eval (fuel+1) b seen si i).run (budget+1) = .error "#REF!")

/--PRIMARY SPEC
Dividing by zero reports #DIV/0! once both sides of the division have been calculated as
numbers. MOD(number, 0) and QUOTIENT(number, 0) also report #DIV/0!, and so does raising 0
to a negative power, such as 0^-1.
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
ABS and MOD report #VALUE! when given the wrong count of numbers. ABS needs exactly one
and MOD exactly two.
-/
def abs_and_mod_reject_wrong_input_count : Prop :=
  (∀ (xs : List Rat) (h : xs.length ≠ 1),
      MathFunctions.apply "ABS" xs = .error "#VALUE!") ∧
  (∀ (xs : List Rat) (h : xs.length ≠ 2),
      MathFunctions.apply "MOD" xs = .error "#VALUE!")

/--PRIMARY SPEC
ROUND reports #NUM! when the number of decimal places asked for, with any fraction
dropped, is above 100 or below -100. For example, 101.9 counts as 101.
-/
def round_rejects_over_100_places : Prop :=
  ∀ (x digits : Rat) (h : (MathFunctions.truncQ digits).natAbs > 100),
    MathFunctions.apply "ROUND" [x,digits] = .error "#NUM!"

/--PRIMARY SPEC
FACT, the factorial function, reports #NUM! for a number below 0 or above 170.
-/
def fact_rejects_out_of_range_input : Prop :=
  ∀ (x : Rat) (h : x < 0 ∨ 170 < x),
    MathFunctions.apply "FACT" [x] = .error "#NUM!"

/--PRIMARY SPEC
LOG(number, base) reports #NUM! if the number or the base is zero or negative, or if the
base is 1. LOG with only one number is not covered.
-/
def log_rejects_invalid_inputs : Prop :=
  ∀ (x base : Rat) (h : x ≤ 0 ∨ base ≤ 0 ∨ base = 1),
    MathFunctions.apply "LOG" [x,base] = .error "#NUM!"

/--PRIMARY SPEC
VAR.S, the sample variance, reports #DIV/0! when given fewer than two numbers.
-/
def sample_variance_too_small : Prop :=
  ∀ (xs : List Rat) (h : xs.length ≤ 1),
    MathFunctions.apply "VAR.S" xs = .error "#DIV/0!"

/--PRIMARY SPEC
On a sheet made of whole rows of 26 columns, moving one cell up, down, left, right, to the
next cell or to the previous cell, starting inside the sheet, always lands inside the
sheet. The arrow keys, Tab and Shift-Tab use these moves, but that link is not proved.
Enter, clicking, Go To and Cmd-arrow jumps are not covered.
-/
def single_step_moves_stay_inside_sheet : Prop :=
  ∀ (i size : Nat) (direction : String)
    (hi : i < size) (hrows : size % 26 = 0),
    moveCell i direction size < size

/--PRIMARY SPEC
When LeanCalc records a change to the workbook, it keeps at most 100 earlier versions for
Undo. What Redo does to the Undo list is not covered.
-/
def undo_keeps_at_most_100_states : Prop :=
  ∀ (m : Phase2.Model) (b : Phase2.Book) (active : Nat)
    (h : (b == m.book) = false),
    (Phase2.updateBook m b active).undo.length ≤ 100

/--PRIMARY SPEC
When LeanCalc refuses a command, such as a paste that does not fit or a file that cannot
be opened, the refusal only shows the message, but earlier steps of that command are not
undone. Such earlier steps can include writing a file. The workbook, Undo history,
selection, file location and unsaved-changes mark stay exactly as they were. This holds
for every command, refused at once or after a question such as a file window.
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
While a command waits for an answer from outside, such as the name you choose in a file
window, LeanCalc changes nothing it remembers except a note of the unfinished command. So
the open workbook is never left half changed while a command waits. The window can still
change, and a file can still be written, while it waits.
-/
def waiting_command_changes_nothing : Prop :=
  ∀ (state : State) (command : _root_.Command) (answers : Array Answer)
    (told : Array Effect) (question : Effect)
    (waits : (applyCommand command).run
      {state := {state with pending := none}, answers := answers} =
      .error (.need told question)),
    (advance state command answers).1 = {state with pending := some {command, answers}}

/--PRIMARY SPEC
Typed or pasted cell text over 4,096 characters is refused, never cut short, by the step
that would store it. A typed entry is refused with a message. When cells are pasted, one
cell that is too long makes that step refuse the whole block. (See the promise on refused
commands.)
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
Twelve editing steps either are refused, leave the workbook exactly as it was, or leave
one that passes LeanCalc's full validity check. They place pasted cells (two forms), move
cut cells, import CSV, sort, rename or delete a sheet, add or remove an object such as a
chart, create or refresh a pivot table, and import functions. They are steps inside
commands, so the formatting that Paste copies afterwards is not covered.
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
LeanCalc's save step records nothing if writing the file fails or no file name is chosen.
A failed write stops it with the failure message. No file name, as when you cancel the
Save window, ends it without changes. Answering No to one of the save's later warnings is
not covered. (See the promise on refused commands.)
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
When the workbook and all its Undo and Redo versions are valid, most commands keep them
all valid. Valid means passing LeanCalc's full validity check, which includes having 1 to
32 sheets with distinct names. This holds however the command's questions are answered. It
does not cover New, Open, Import ODS, Close or starting the app, which replace the
workbook, nor Add Sheet (including Shift-F11), Fill Down, Fill Right, Paste or Expand to
1,000 rows.
-/
def checked_commands_keep_the_workbook_valid : Prop :=
  ∀ (state : State) (command : _root_.Command) (answers : Array Answer)
    (covered : ¬ NotCoveredByValidityPromise command)
    (valid : SoundWorkbook state.workbook),
    SoundWorkbook (advance state command answers).1.workbook

end LeanCalcSpec
