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
LeanCalc's basic step for writing text into one cell of a sheet puts exactly that text
there and changes no other cell. Every other cell on the sheet keeps its contents, and the
sheet keeps its size. This is about what cells contain, not the results of formulas that
refer to them.
-/
def cell_write_integrity : Prop :=
  (∀ (s : Sheet) (i : Nat) (v : String) (h : i < s.size),
      (s.setIfInBounds i v).get i = v) ∧
  (∀ (s : Sheet) (i j : Nat) (v : String) (h : j ≠ i),
      (s.setIfInBounds i v).get j = s.get j) ∧
  (∀ (s : Sheet) (i : Nat) (v : String),
      (s.setIfInBounds i v).size = s.size)

/--PRIMARY SPEC
If there is something to undo, LeanCalc's undo step followed straight away by its redo
step gives back the workbook and the active sheet exactly as they were. Likewise, if there
is something to redo, a redo step followed straight away by an undo step gives them back.
This is about the undo and redo steps themselves, not the rest of the Undo and Redo
commands, such as first storing text you are still typing. The selection and other screen
settings are not covered.
-/
def undo_redo_restore : Prop :=
  (∀ (m : Phase2.Model) (s : Phase2.Snapshot)
      (rest : List Phase2.Snapshot) (h : m.undo = s::rest),
      (Phase2.redoModel (Phase2.undoModel m)).toSnapshot = m.toSnapshot) ∧
  (∀ (m : Phase2.Model) (s : Phase2.Snapshot)
      (rest : List Phase2.Snapshot) (h : m.redo = s::rest),
      (Phase2.undoModel (Phase2.redoModel m)).toSnapshot = m.toSnapshot)

/--PRIMARY SPEC
When LeanCalc records an edit that changes the workbook, it empties the Redo list, so
edits you undid earlier can no longer be redone. This is about the step that records an
edit, not about Undo or Redo themselves.
-/
def changed_edit_clears_redo : Prop :=
  ∀ (m : Phase2.Model) (b : Phase2.Book) (active : Nat)
    (h : (b == m.book) = false),
    (Phase2.updateBook m b active).redo = []

/--PRIMARY SPEC
When there is nothing to undo, LeanCalc's undo step leaves the workbook, the active sheet
and the Undo and Redo lists exactly as they were. The same holds for the redo step when
there is nothing to redo. This is about those steps themselves, not the rest of the Undo
and Redo commands, such as first storing text you are still typing. The selection is not
covered.
-/
def empty_undo_redo : Prop :=
  (∀ (m : Phase2.Model) (h : m.undo = []),
      Phase2.undoModel m = m) ∧
  (∀ (m : Phase2.Model) (h : m.redo = []),
      Phase2.redoModel m = m)

/--PRIMARY SPEC
LeanCalc's step for making a blank grid of cells gives a grid in which every cell is
empty, whatever its size. Add Sheet and New make their sheets another way and are not
covered here.
-/
def new_sheet_cells_are_empty : Prop :=
  ∀ (size i : Nat),
    (Sheet.blank size).get i = ""

/--PRIMARY SPEC
When LeanCalc records an edit that changes the workbook, it adds exactly one Undo step,
and one Undo straight after gives back the workbook and active sheet as they were just
before the edit. Only the most recent 100 Undo steps are kept. This is about the step that
records an edit.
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
Each of LeanCalc's main editing steps that succeeds and changes the workbook can be taken
back with one Undo straight after that step, which gives back the workbook and active
sheet exactly as they were. The steps change, clear, paste, fill, move or sort cells,
insert or delete rows or columns, import a CSV file, or format cells or columns. They also
add, rename or delete a sheet, add or remove a chart, image or other object, create or
refresh a pivot table, and import custom functions. The only other case is a step that
leaves the workbook and the Undo and Redo lists exactly as they were. A command can run
several of these steps, and the promise is about each one.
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
The step that stores a cell's new contents changes nothing in the workbook except cells on
the same sheet. The number of sheets and the active sheet stay the same, every other sheet
is untouched, and every sheet keeps its name, cell formatting, column settings and
inserted objects. Paste, Fill, Sort and other commands use other steps and are not
covered.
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
The formatting step never changes what your cells contain. Changing cell formatting, such
as number format, font, colour or bold, or a column's width or alignment, leaves every
cell's contents, the sheet names, the inserted objects and the active sheet exactly as
they were. This is about what is stored, not results calculated from it. It covers the
formatting step itself, not the rest of the command, such as first storing text you are
still typing. Conditional colours are not covered.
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
LeanCalc's starting state, before any command has run, has one sheet, with every cell
empty and no cell formatting, column settings or inserted objects. There is nothing to
undo or redo, nothing on LeanCalc's own clipboard, and the workbook is not yet linked to
any file.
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
While every result stored for reuse matches a calculation from LeanCalc's working copy of
the workbook, the value given for any cell within the sheet size limit matches one, and
the stored results keep matching. Having no stored results always counts as matching. This
does not prove that the stored results still match after an edit. In that working copy
each formula has been worked out once. That those values are right is tested, not proved.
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
When you search for some text on the sheet in view, Find reports a cell whenever some
cell's typed contents or calculated value contains that text. Every cell it reports does
match. The calculated value is taken before number formatting, and upper and lower case
are ignored for the letters A to Z only.
-/
def find_misses_nothing : Prop :=
  ∀ (model : Phase2.Model) (query : String) (afterCell : Nat),
    (∀ cell, Presentation.findCell model query afterCell = some cell →
      Presentation.matchesQuery model query cell = true ∧ cell < model.sheet.size) ∧
    (Presentation.findCell model query afterCell = none →
      query = "" ∨ ∀ cell, cell < model.sheet.size → Presentation.matchesQuery model query cell = false) ∧
    (∀ cell, cell < model.sheet.size → cell ∈ Presentation.findOrder model.sheet.size afterCell)

/--PRIMARY SPEC
When you finish typing text of at most 4,096 characters into a cell, LeanCalc stores
exactly that text there, provided the text has no invisible zero character and the result
passes its validity check. The workbook then is exactly what you get by putting the text,
unchanged, into that cell. The validity check includes any validation rule on the cell.
The storing step itself leaves the selection and the file details as they were. A formula
you are building while another sheet is on show is not covered.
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
Apart from New, Open, Import ODS, Close and starting the app, a command changes the
workbook only by edits that one Undo takes back, by Undo or Redo, or by switching sheets.
Those five can replace the whole workbook and are not covered. This holds whatever you
type, choose or load. A command can take several of these steps. For example, storing text
you are still typing can be a step of its own. Undoing a whole multi-step command is not
covered.
-/
def every_change_is_a_recorded_step : Prop :=
  ∀ (state : State) (command : _root_.Command) (answers : Array Answer)
    (ordinary : ¬ MayReplaceWorkbook command),
    WorkbookSteps state.workbook (advance state command answers).1.workbook

end LeanCalcSpec
