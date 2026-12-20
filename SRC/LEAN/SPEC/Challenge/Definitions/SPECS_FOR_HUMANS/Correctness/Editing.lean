import CODE.Command
import CODE.Presentation
import CODE.Features
import CODE.State

/-!
# Editing integrity and undo/redo

These contracts protect cell contents and recorded workbook snapshots. Undo/redo equalities concern the snapshot, including the active sheet, rather than every internal history or UI field.

These are user-facing promises, subject to the premises in each statement.
Their proofs live in PROOFS; supporting specs are kept in SECONDARY_SPECS.
-/

-- Named premises make contracts readable even when their proof terms are unused.
set_option linter.unusedVariables false
namespace LeanCalcSpec

/--PRIMARY SPEC
Changing an existing cell stores exactly the supplied contents. Changing any cell leaves
every other cell’s stored contents on that sheet and the sheet’s size unchanged. This
concerns stored entries, not the displayed results of formulas that depend on them.
-/
def cell_write_integrity : Prop :=
  (∀ (s : Sheet) (i : Nat) (v : String) (h : i < s.size),
      (s.setIfInBounds i v).get i = v) ∧
  (∀ (s : Sheet) (i j : Nat) (v : String) (h : j ≠ i),
      (s.setIfInBounds i v).get j = s.get j) ∧
  (∀ (s : Sheet) (i : Nat) (v : String),
      (s.setIfInBounds i v).size = s.size)

/--PRIMARY SPEC
If an undo is available, Undo followed immediately by Redo restores the workbook and
active sheet. Likewise, an available Redo followed immediately by Undo restores them. This
concerns the workbook and active sheet, not every editing or screen setting.
-/
def undo_redo_restore : Prop :=
  (∀ (m : Phase2.Model) (s : Phase2.Snapshot)
      (rest : List Phase2.Snapshot) (h : m.undo = s::rest),
      (Phase2.redoModel (Phase2.undoModel m)).toSnapshot = m.toSnapshot) ∧
  (∀ (m : Phase2.Model) (s : Phase2.Snapshot)
      (rest : List Phase2.Snapshot) (h : m.redo = s::rest),
      (Phase2.undoModel (Phase2.redoModel m)).toSnapshot = m.toSnapshot)

/--PRIMARY SPEC
Changing the workbook clears the previous Redo choices, so previously undone edits cannot
be reapplied through Redo.
-/
def changed_edit_clears_redo : Prop :=
  ∀ (m : Phase2.Model) (b : Phase2.Book) (active : Nat)
    (h : (b == m.book) = false),
    (Phase2.updateBook m b active).redo = []

/--PRIMARY SPEC
If there is nothing to undo, Undo changes nothing in the stored workbook or editing state.
The same applies to Redo when there is nothing to redo.
-/
def empty_undo_redo : Prop :=
  (∀ (m : Phase2.Model) (h : m.undo = []),
      Phase2.undoModel m = m) ∧
  (∀ (m : Phase2.Model) (h : m.redo = []),
      Phase2.redoModel m = m)

/--PRIMARY SPEC
Every cell of a new blank sheet is empty.
-/
def new_sheet_cells_are_empty : Prop :=
  ∀ (size i : Nat),
    (Sheet.blank size).get i = ""

/--PRIMARY SPEC
When a change to the workbook is recorded, exactly one Undo step is added, holding the
workbook and active sheet as they were just before, and one Undo then restores them.
Only the most recent 100 steps are kept. This concerns the step that records a change.
-/
def recorded_change_is_one_undo_step : Prop :=
  ∀ (m : Phase2.Model) (b : Phase2.Book) (active : Nat)
    (changed : (b == m.book) = false),
    (Phase2.updateBook m b active).undo = (m.toSnapshot :: m.undo).take 100 ∧
    (Phase2.undoModel (Phase2.updateBook m b active)).toSnapshot = m.toSnapshot

/-- Vocabulary for the next promise: going from `before` to `after` either left the
workbook's sheets and the Undo and Redo history untouched, or one Undo from `after`
gives back the workbook and active sheet of `before`. -/
def UndoReverses (before after : Phase2.Model) : Prop :=
  (after.book = before.book ∧ after.undo = before.undo ∧ after.redo = before.redo) ∨
  (Phase2.undoModel after).toSnapshot = before.toSnapshot

/--PRIMARY SPEC
Each editing operation can be taken back with one Undo, which restores the workbook and
active sheet exactly as they were before it. The operations are: changing a cell,
clearing cells, pasting, filling down or right, moving cells, inserting or deleting a
row or column, importing CSV, sorting, formatting cells, changing a column setting,
adding, renaming or deleting a sheet, adding or removing an object, creating or
refreshing a pivot table, and importing custom functions. The only exception is an
operation that alters nothing in the workbook, which also leaves the history untouched.
A menu command may combine several of these operations; this promise is about each one.
-/
def every_edit_can_be_undone : Prop :=
  (∀ (m : Phase2.Model) (i : Nat) (v : String), UndoReverses m (Phase2.editCell m i v)) ∧
  (∀ (m : Phase2.Model) (r : Phase2.Rect), UndoReverses m (Phase2.clearRect m r)) ∧
  (∀ (m : Phase2.Model) (r : Phase2.Rect) (format : String),
    UndoReverses m (Presentation.formatCells m r format)) ∧
  (∀ (m : Phase2.Model) (column width : Nat) (alignment : String),
    UndoReverses m (Presentation.columnStyle m column width alignment)) ∧
  (∀ (m after : Phase2.Model) (dest : Nat) (table : Phase2.Table) (origin : Option (Nat × Nat))
    (done : Phase2.pasteTable m dest table origin = .ok after), UndoReverses m after) ∧
  (∀ (m after : Phase2.Model) (r : Phase2.Rect) (table : Phase2.Table) (origin : Option (Nat × Nat))
    (done : Phase2.pasteSelection m r table origin = .ok after), UndoReverses m after) ∧
  (∀ (m after : Phase2.Model) (r : Phase2.Rect) (down : Bool)
    (done : Phase2.fillRect m r down = .ok after), UndoReverses m after) ∧
  (∀ (m after : Phase2.Model) (sourceSheet : Nat) (r : Phase2.Rect) (dest : Nat)
    (done : Phase2.moveRect m sourceSheet r dest = .ok after), UndoReverses m after) ∧
  (∀ (m after : Phase2.Model) (rows insert : Bool) (position : Nat)
    (done : Phase2.structureEdit m rows insert position = .ok after), UndoReverses m after) ∧
  (∀ (m after : Phase2.Model) (text : String) (delimiter : Char)
    (done : Phase2.importCSV m text delimiter = .ok after), UndoReverses m after) ∧
  (∀ (m after : Phase2.Model) (r : Phase2.Rect) (column : Nat) (descending : Bool)
    (done : Presentation.sortRows m r column descending = .ok after), UndoReverses m after) ∧
  (∀ (m after : Phase2.Model) (name : String)
    (done : Phase2.addSheet m name = .ok after), UndoReverses m after) ∧
  (∀ (m after : Phase2.Model) (name : String)
    (done : Phase2.renameSheet m name = .ok after), UndoReverses m after) ∧
  (∀ (m after : Phase2.Model)
    (done : Phase2.deleteSheet m = .ok after), UndoReverses m after) ∧
  (∀ (m after : Phase2.Model) (object : Phase2.SheetObject)
    (done : Features.addObject m object = .ok after), UndoReverses m after) ∧
  (∀ (m after : Phase2.Model) (index : Nat)
    (done : Features.removeObject m index = .ok after), UndoReverses m after) ∧
  (∀ (m after : Phase2.Model) (name : String) (r : Phase2.Rect) (group value : Nat) (aggregate : String)
    (done : Features.createPivot m name r group value aggregate = .ok after), UndoReverses m after) ∧
  (∀ (m after : Phase2.Model)
    (done : Features.refreshPivot m = .ok after), UndoReverses m after) ∧
  (∀ (m after : Phase2.Model) (text : String)
    (done : Features.importFunctions m text = .ok after), UndoReverses m after)

/--PRIMARY SPEC
Changing a cell leaves the rest of the workbook alone: the number of sheets and the
active sheet stay the same, every other sheet is untouched, and on the changed sheet the
name, cell formatting, column settings and inserted objects stay the same.
-/
def cell_edit_leaves_rest_of_workbook : Prop :=
  ∀ (m : Phase2.Model) (i : Nat) (v : String),
    (Phase2.editCell m i v).book.size = m.book.size ∧
    (Phase2.editCell m i v).active = m.active ∧
    (∀ (j : Nat) (other : j ≠ m.active),
      (Phase2.editCell m i v).book[j]? = m.book[j]?) ∧
    (∀ (j : Nat),
      ((Phase2.editCell m i v).book[j]?).map (fun s => (s.name, s.styles, s.columns, s.objects)) =
      (m.book[j]?).map (fun s => (s.name, s.styles, s.columns, s.objects)))

/--PRIMARY SPEC
Formatting changes only how cells look. Changing a number format, font, colour, bold,
italic, text layout, column width or alignment leaves the contents of every cell, the
sheet names, the inserted objects and the active sheet exactly as they were. This
concerns what is stored, not a proof about what is then calculated from it.
-/
def formatting_keeps_contents : Prop :=
  (∀ (m : Phase2.Model) (r : Phase2.Rect) (format : String) (j : Nat),
    (Presentation.formatCells m r format).active = m.active ∧
    ((Presentation.formatCells m r format).book[j]?).map
        (fun s => (s.name, s.cells, s.columns, s.objects)) =
      (m.book[j]?).map (fun s => (s.name, s.cells, s.columns, s.objects))) ∧
  (∀ (m : Phase2.Model) (column width : Nat) (alignment : String) (j : Nat),
    (Presentation.columnStyle m column width alignment).active = m.active ∧
    ((Presentation.columnStyle m column width alignment).book[j]?).map
        (fun s => (s.name, s.cells, s.styles, s.objects)) =
      (m.book[j]?).map (fun s => (s.name, s.cells, s.styles, s.objects)))

/--PRIMARY SPEC
LeanCalc starts with one empty, unformatted sheet: every cell is empty, there is no cell
formatting, column setting or inserted object, nothing to undo or redo, nothing on
LeanCalc's own clipboard, and no file location.
-/
def new_session_starts_empty : Prop :=
  let start : State := {}
  start.workbook.book.size = 1 ∧
  (∀ (i : Nat), start.workbook.sheet.get i = "") ∧
  (∀ (s : Phase2.NamedSheet) (first : start.workbook.book[0]? = some s),
    s.styles = #[] ∧ s.columns = #[] ∧ s.objects = #[]) ∧
  start.workbook.undo = [] ∧ start.workbook.redo = [] ∧
  start.clipboard = none ∧ start.file.path = "" ∧ start.pending = none

/-- Vocabulary for the next promise: every result LeanCalc has stored for later reuse
equals what a full recalculation of the stored workbook would give. -/
def FreshResults (cache : Incremental.Cache) : Prop :=
  ∀ (sheet cell : Nat) (shown : String), cell < maxCells →
    cache.values[sheet*maxCells+cell]? = some (some shown) →
    shown = Phase2.cellDisplay cache.book sheet cell

/-- Vocabulary: what a full recalculation shows for one cell. -/
def fullRecalculation (book : Phase2.Book) (sheet cell : Nat) : String :=
  if book[sheet]!.cells[cell]! == "" then "" else Phase2.cellDisplay book sheet cell

/--PRIMARY SPEC
Reusing stored results never shows a stale value, as long as the stored results are
fresh. When every stored result equals what a full recalculation would give, the result
shown for any cell also equals a full recalculation, and the stored results stay fresh
afterwards. A store with no results in it, which is what LeanCalc starts from after
opening a file or defining a function, is always fresh. Not proved here: that the stored
results are still fresh after an edit, which is the step that decides which results to
throw away. The full recalculation meant here reads LeanCalc's own copy of the workbook,
in which each formula has been calculated once, in dependency order, and its result noted
for the formulas that use it. That the noted results are right is tested, not proved.
-/
def reused_results_match_full_recalculation : Prop :=
  (∀ (cache : Incremental.Cache) (sheet cell : Nat)
      (inSheet : cell < maxCells) (fresh : FreshResults cache),
      (Incremental.display cache sheet cell).1 = fullRecalculation cache.book sheet cell ∧
      (Incremental.display cache sheet cell).2.book = cache.book ∧
      FreshResults (Incremental.display cache sheet cell).2) ∧
  (∀ (book : Phase2.Book) (reverse : Std.HashMap Incremental.Key (List Incremental.Key)),
      FreshResults {book := book, values := {}, reverse := reverse})

/--PRIMARY SPEC
Find misses nothing. A cell matches when its stored contents or what it shows contains
the search text, ignoring upper and lower case. Whenever Find reports a cell, that cell
is on the sheet and matches. Whenever Find reports nothing, either the search text is
empty or no cell on the sheet matches. Find looks at every cell of the sheet, starting
just after the current one and wrapping round.
-/
def find_misses_nothing : Prop :=
  ∀ (model : Phase2.Model) (query : String) (afterCell : Nat),
    (∀ cell, Presentation.findCell model query afterCell = some cell →
      Presentation.matchesQuery model query cell = true ∧ cell < model.sheet.size) ∧
    (Presentation.findCell model query afterCell = none →
      query = "" ∨ ∀ cell, cell < model.sheet.size → Presentation.matchesQuery model query cell = false) ∧
    (∀ cell, cell < model.sheet.size → cell ∈ Presentation.findOrder model.sheet.size afterCell)

/--PRIMARY SPEC
What you type is what is stored. When the text you typed is at most 4,096 characters,
has no NUL character, and the resulting workbook passes the validity check, storing it
succeeds and the workbook becomes exactly the result of putting that text, unchanged,
into the selected cell. The selection and the file record are not touched. (By
`cell_write_integrity`, the selected cell then holds exactly the typed text.) This is
about typing into a cell on the sheet in view. A formula that is still open while
another sheet is on show, so that cells there can be picked, is stored in the cell it
was started in.
-/
def typed_text_is_stored_exactly : Prop :=
  ∀ (turn : Turn) (typed : String)
    (next : turn.answers[turn.used]? = some (.text typed))
    (fits : typed.length ≤ 4096) (noNul : typed.contains '\u0000' = false)
    (inView : turn.state.selection.editHome = none)
    (accepted :
      ((edit turn.state.workbook turn.state.selection.cell typed).book != turn.state.workbook.book) = true →
      Phase2.validateBook (edit turn.state.workbook turn.state.selection.cell typed).book = .ok ()),
    ∃ after, commit turn = .ok ((), after) ∧
      after.state.workbook = edit turn.state.workbook turn.state.selection.cell typed ∧
      after.state.selection = turn.state.selection ∧ after.state.file = turn.state.file

/-- Vocabulary for the next promise: one permitted change to the workbook. It is an
editing step that one Undo takes back (or that altered nothing), an Undo, a Redo, or a
switch to another sheet. -/
def WorkbookStep (before after : Phase2.Model) : Prop :=
  UndoReverses before after ∨ after = Phase2.undoModel before ∨ after = Phase2.redoModel before ∨
  ∃ sheet, after = {before with active := sheet}

/-- Vocabulary: any number of permitted changes, one after another. -/
inductive WorkbookSteps : Phase2.Model → Phase2.Model → Prop
  | refl (a : Phase2.Model) : WorkbookSteps a a
  | tail {a b c : Phase2.Model} : WorkbookSteps a b → WorkbookStep b c → WorkbookSteps a c

/-- Vocabulary: the commands that may replace the whole workbook with another one. -/
def MayReplaceWorkbook : _root_.Command → Prop
  | .newWorkbook | .close | .openDialog | .openDocuments _ | .importODS | .start _ => True
  | _ => False

/--PRIMARY SPEC
Every change to the workbook is recorded. Apart from New, Open, Import ODS, Close and
starting the app, which replace the whole workbook, no command ever changes the workbook
except by a sequence of permitted steps: an editing step that one Undo takes back, an
Undo, a Redo, or a switch to another sheet. This holds for all other commands, whatever
you type and whatever answers they receive. A command may take more than one step: text
you are still typing is stored first, as a step of its own, before the command acts.
-/
def every_change_is_a_recorded_step : Prop :=
  ∀ (state : State) (command : _root_.Command) (answers : Array Answer)
    (ordinary : ¬ MayReplaceWorkbook command),
    WorkbookSteps state.workbook (advance state command answers).1.workbook

end LeanCalcSpec
