import Std.Data.TreeMap
import Std.Data.HashMap
import Init.Data.Rat
/-!
# The state

Everything LeanCalc remembers is one value of type `State`, defined at the end
of this file. This file contains data types and nothing else: no function
that reads or changes them. A new setting becomes a new field here, not a
variable somewhere else.

The file also lists every `Command` the engine accepts, every `Effect` it can
ask the outside world to carry out, and every `Answer` it can get back, and the
three numbers that fix how many rows a sheet has.
-/

/-- Rows in a new sheet, as in Google Sheets. A sheet always has the 26 columns A to Z.
A .lcalc file keeps the rows it was saved with, so one saved by LeanCalc 0.7.2 or
earlier can have 100. An .xlsx, .ods or .csv file opens with at least this many. -/
def rowCount : Nat := 1000
/-- Rows that Sheet > Add 1,000 more rows adds to the sheet each time. -/
def addedRows : Nat := 1000
/-- The most rows a sheet can have. Chosen by measurement: with every column filled, a
sheet this size opens, recalculates, saves and takes an edit in under about two seconds
(README-app.md). -/
def maxRows : Nat := 20000
/-- Cells in a sheet of `maxRows` rows. A cell is known across the workbook by the
number `sheet * maxCells + cell`, which is different for every cell of every sheet. -/
def maxCells : Nat := maxRows * 26

/-- What a formula can calculate: an exact number or a text. -/
inductive Phase2.Value where
  | number : Rat → Value
  | text : String → Value
  deriving Inhabited, BEq

/-- The cells of one sheet. `size` counts cells (rows of 26 columns); `entries`
holds the typed text of the cells that are not empty, by position. `known` holds
results already calculated for formula cells, so that a cell used many times is
calculated once. Only `Incremental.settle` fills it, in a copy of the workbook that
is used for reading values. It is empty in the workbook being edited, it is never
saved, and any change to the cells empties it. -/
structure Sheet where
  size : Nat
  entries : Std.TreeMap Nat String := {}
  known : Std.TreeMap Nat (Except String Phase2.Value) := {}
  deriving Inhabited

namespace Phase2

/-- How one cell looks. -/
structure CellStyle where
  cell : Nat
  numberFormat : String := "general"
  bold : Bool := false
  italic : Bool := false
  underline : Bool := false
  strike : Bool := false
  foreground : String := "#202124"
  background : String := "#ffffff"
  fontFamily : String := "default"
  fontSize : Nat := 13
  textLayout : String := "clip"
  deriving Inhabited, BEq

/-- How one column looks. -/
structure ColumnStyle where
  column : Nat
  width : Nat := 105
  alignment : String := "w"
  deriving Inhabited, BEq

/-- A named range, validation rule, conditional colour, chart, image, pivot
table or custom function. Declarative: no object executes external code. -/
structure SheetObject where
  kind : String
  title : String
  first : Nat := 0
  last : Nat := 0
  options : Array String := #[]
  data : String := ""
  deriving Inhabited, BEq

/-- One sheet with its name, formatting and objects. A new sheet has `rowCount`
rows of 26 columns. -/
structure NamedSheet where
  name : String := "Sheet1"
  cells : Sheet := {size := rowCount * 26}
  styles : Array CellStyle := #[]
  columns : Array ColumnStyle := #[]
  objects : Array SheetObject := #[]
  deriving Inhabited

/-- A workbook: its sheets, in tab order. -/
abbrev Book := Array NamedSheet

/-- What Undo and Redo move between, and what a `.lcalc` file stores. -/
structure Snapshot where
  book : Book := #[{}]
  active : Nat := 0
  deriving Inhabited

/-- The workbook with its history. -/
structure Model extends Snapshot where
  undo : List Snapshot := []
  redo : List Snapshot := []
  deriving Inhabited

/-- A block of cells on one sheet. -/
structure Rect where
  top : Nat
  left : Nat
  bottom : Nat
  right : Nat
  deriving Inhabited, BEq

/-- Rows of cell text, as copied or read from a text file. -/
abbrev Table := Array (Array String)

end Phase2

namespace Incremental
abbrev Key := Nat
/-- Calculated values and which cells depend on which. A cache: everything in
it can be recomputed from the workbook. -/
structure Cache where
  book : Phase2.Book := #[]
  values : Std.HashMap Key (Option String) := {}
  reverse : Std.HashMap Key (List Key) := {}
  calculations : Nat := 0
  deriving Inhabited
end Incremental

/-- The last block copied or cut inside LeanCalc. -/
structure CellClipboard where
  book : Phase2.Book
  sourceSheet : Nat
  rect : Phase2.Rect
  table : Phase2.Table
  text : String
  cut : Bool

/-- A range being picked with the mouse while a formula is typed. -/
structure FormulaPick where
  owner : Nat
  sheet : Nat
  widget : String
  beforeText : String
  afterText : String
  anchor : Nat
  endpoint : Nat
  /-- The sheet name to write before the reference, such as `'Data'!`, when
  the picked cells are on a different sheet from the formula. -/
  sheetPrefix : String := ""
  deriving Inhabited

/-- Every command the engine accepts. Nothing else changes the state. -/
inductive Command where
  /-- Build the window; optionally open the file named on the command line. -/
  | start (path : Option String)
  | openDocuments (paths : Array String)
  | pickStart (row col : Nat) (widget : String) (caret : Nat) (selection : Option (Nat × Nat))
  | pickMove (row col : Nat)
  | pickEnd
  | select (row col : Nat) (extend : Bool)
  | goto (text : Option String)
  | selectAll
  | selectRow
  | selectColumn
  | jump (target : String) (extend : Bool)
  | nextSheet
  | previousSheet
  | quickSheet
  | fillEntry
  | recalculate
  | formatCellsDialog
  | beginEdit
  | type (text : String)
  | applyEdit
  | move (direction : String)
  | cancelEdit
  | save
  | saveAs
  | showObjects
  | removeObject (answer : Option String)
  | addObject (kind : String) (title rule : Option String)
  | insertImage (path : Option String)
  | pivot (name spec : Option String)
  | refreshPivot
  | defineFunction (declaration : Option String)
  | importFunctions (path : Option String)
  | exportFunctions (path : Option String)
  | expand
  | format (name : String)
  | autofit (column : Option Nat)
  | setColumnWidth (column : Option Nat) (width : Nat)
  | headerSelect (axis : String) (index : Nat) (extend : Bool)
  | align (alignment : String)
  | width
  | find (query : Option String)
  | findNext
  | sort (descending : Bool)
  | filter (text : Option String)
  | clearFilter
  | exportHTML
  | print
  | newWorkbook
  | close
  | openDialog
  | quit
  | undo
  | redo
  | extendMove (direction : String)
  | sheet (index : Nat)
  | addSheet (name : Option String)
  | renameSheet (name : Option String)
  | deleteSheet
  | structureEdit (rows insert : Bool)
  | fill (down : Bool)
  | clear
  | copy
  | cut
  | paste
  | importODS
  | exportODS
  | importCSV (delimiter : Char)
  | exportCSV (delimiter : Char)
  | help
  deriving Inhabited

/-- Everything the engine can ask the outside world to do. The engine never
does any of these itself: it returns them as data, and the loop carries each
one out with the matching tool. -/
inductive Effect where
  /-- One command for the window toolkit (draw, show a dialog, read a field). -/
  | window (command : Array String)
  /-- The full, canonical form of a file name. -/
  | realPath (path : String)
  /-- Is this name a file, a directory, or missing? -/
  | fileKind (path : String)
  /-- The size of a file in bytes. -/
  | fileSize (path : String)
  | readFile (path : String)
  /-- Replace a file with these contents, all at once. -/
  | writeFile (path : String) (contents : ByteArray)
  /-- Turn the contents of an ODS, XLSX, Numbers or XLS file into a workbook. -/
  | decodeForeign (extension : String) (contents : ByteArray)
  /-- Turn a workbook into the contents of an ODS, XLSX or Numbers file. -/
  | encodeForeign (extension : String) (book : Phase2.Book) (active : Nat) (created : Bool)
  /-- Does this XLSX or Numbers file carry LeanCalc's own marker? -/
  | createdHere (path : String)
  /-- Typeset a page description as a PDF document. -/
  | pdf (description : String)
  /-- The window size remembered from last time, if any. -/
  | recallWindowSize
  /-- Remember this window size for next time. The tool stores a size and nothing else. -/
  | rememberWindowSize (size : String)

/-- What comes back from carrying out an `Effect`. -/
inductive Answer where
  | text (value : String)
  | bytes (value : ByteArray)
  | missing
  | workbook (book : Phase2.Book) (active : Nat)
  | done
  | failed (message : String)

/-- One step's worth of work for the outside world: carry the effect out and
forget its answer (`tell`), or carry it out and send the answer back to the
engine as the next request (`ask`). -/
inductive Action where
  | tell (effect : Effect)
  | ask (effect : Effect)

/-- What the engine is sent. -/
inductive Request where
  | command (command : Command)
  /-- The answer to the `ask` that ended the previous step. -/
  | answer (answer : Answer)
  /-- A `tell` could not be carried out. -/
  | failed (message : String)

/-- A run of Tab presses: the column it began in, and the sheet and cell the
selection had reached when Tab was last pressed. Enter after such a run goes to
the next row in the starting column. The run is over as soon as the selection
is anywhere else. -/
structure TabRun where
  column : Nat
  cell : Nat
  sheet : Nat
  deriving BEq, Inhabited

/-- The current cell, the other corner of a selected block, a range being
picked for a formula, and what Enter and cross-sheet picking need to remember. -/
structure Selection where
  cell : Nat := 0
  anchor : Option Nat := none
  pick : Option FormulaPick := none
  tabRun : Option TabRun := none
  /-- Set while a formula is being built with another sheet on show, so that
  cells there can be picked: the sheet and cell the formula belongs to. -/
  editHome : Option (Nat × Nat) := none

/-- What the app knows about the file behind the workbook. -/
structure FileRecord where
  /-- Where the file is; empty for a workbook never saved. -/
  path : String := ""
  /-- The bytes last read from or written to it, to notice changes on disk. -/
  original : Option ByteArray := none
  /-- The workbook as last saved, for the unsaved-changes question. -/
  saved : Phase2.Book := #[{}]
  /-- Comma or semicolon, for CSV files. -/
  csvDelimiter : Char := ','

/-- The current search text and filter. -/
structure Search where
  findText : String := ""
  filterText : String := ""
  filterColumn : Nat := 0
  filteredSheet : Nat := 0

/-- What the window was last told to show, so that the next view sends only
the differences. A cache: clearing it only makes the next view send more. -/
structure Screen where
  rendered : Phase2.Snapshot × Sheet := ({book := #[]}, {size := 0})
  selection : List Nat := []
  formulaRange : List Nat := []
  styles : Option (Array Phase2.CellStyle × Array Phase2.ColumnStyle) := none
  conditions : List (Nat × String) := []
  gridRows : Nat := 100
  filterPainted : Bool := false
  /-- The font family the window toolkit uses for plain cells, asked for once
  at start-up, so that cells with the default font look the same whether or
  not they carry other formatting. -/
  defaultFamily : String := "Helvetica"
  /-- The size the window toolkit reports for its default font. Cell sizes are scaled so
  that size 13, the default cell size, is drawn at exactly this size. -/
  defaultSize : Int := 13

/-- A command that is waiting for an answer from the outside world, with the
answers it has received so far. -/
structure Pending where
  command : Command
  answers : Array Answer

/-- Everything LeanCalc remembers. There is one open workbook. -/
structure State where
  /-- The workbook with its Undo and Redo history. -/
  workbook : Phase2.Model := {}
  selection : Selection := {}
  file : FileRecord := {}
  clipboard : Option CellClipboard := none
  search : Search := {}
  /-- Cache of calculated results. -/
  results : Incremental.Cache := {}
  /-- Cache of what the window shows. -/
  screen : Screen := {}
  /-- The command in progress, if it is waiting for an answer. -/
  pending : Option Pending := none

instance : Inhabited State := ⟨{}⟩
