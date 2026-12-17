import Challenge.Definitions.SPECS_FOR_HUMANS.Correctness.Arithmetic
import CODE.Command

/-!
# Security: effect-free calculation and decoding adapters

These specific adapters perform no IO primitives in the stated cases. Consequently they cannot themselves perform network IO or file reads/writes in the Lean IO model. This does not certify network isolation of the application, its native runtime, Tcl/Tk, the operating system or external converters.

These are user-facing promises, subject to the premises in each statement.
Their proofs live in PROOFS; supporting specs are kept in SECONDARY_SPECS.
See Requirements.txt in this folder for requested guarantees not yet proved.
-/

set_option linter.unusedVariables false
namespace LeanCalcSpec

/--PRIMARY SPEC
If the contents of a .lcalc file have been loaded but turn out to be unreadable, the part
of LeanCalc that interprets them only reports the error; it does not touch any file or the
network.
-/
def native_read_error_is_effect_free : Prop :=
  ∀ (path : String) (bytes : ByteArray) (message : String)
    (ext : FileFormats.extension path = "lcalc")
    (decoded : NativePersistence.decodeBytes bytes = .error message),
    FileFormats.read path bytes = Engine.fail message

/--PRIMARY SPEC
If you close the Open window without choosing a file, LeanCalc does nothing at all:
nothing it remembers changes, and it reads no file, writes no file and draws nothing.
-/
def cancelled_open_does_nothing : Prop :=
  ∀ (state : State)
    (asked : state.pending = some {command := .openDialog, answers := #[]}),
    step state (.answer (.text "")) = ({state with pending := none}, #[])

/-- Vocabulary for the next promise: the commands during which LeanCalc's logic may
ask for a file to be written. The first line is Save, Save As, the exports and Print to
PDF. The second is the commands that first offer to save unsaved changes. Starting the
app is listed only because the next promise has not been proved for it. -/
def MayWriteFile : _root_.Command → Prop
  | .save | .saveAs | .exportCSV _ | .exportODS | .exportHTML | .exportFunctions _ | .print => True
  | .newWorkbook | .close | .quit | .openDialog | .openDocuments _ | .importODS => True
  | .start _ => True
  | _ => False

/--PRIMARY SPEC
LeanCalc's logic asks for a file to be written only during Save, Save As, an Export or
Print to PDF, or when New, Open, Import ODS, Close or Quit first offer to save unsaved
changes. No other command ever asks for a file to be written, whatever you type and
whatever answers it receives. Starting the app is not covered by this promise. The
promise is about what LeanCalc's own logic requests; the window toolkit and the file
converters it calls are outside it. One thing is stored outside this promise: Close and
Quit remember the window's size, through a separate tool that can store a window size
and nothing else.
-/
def only_save_and_export_write_files : Prop :=
  ∀ (state : State) (command : _root_.Command) (answers : Array Answer)
    (path : String) (contents : ByteArray)
    (requested : Action.tell (.writeFile path contents) ∈ (advance state command answers).2 ∨
      Action.ask (.writeFile path contents) ∈ (advance state command answers).2),
    MayWriteFile command

/-- Vocabulary for the next promise: the commands during which LeanCalc's logic may
ask to read a file's contents. Opening and importing read the chosen file, and Insert >
PNG image reads the chosen picture. Saving reads the destination to check whether it
changed on disk, and New, Close and Quit may save first. Starting the app may open a file
handed to it. -/
def MayReadFile : _root_.Command → Prop
  | .openDialog | .openDocuments _ | .importODS | .importCSV _ | .importFunctions _ => True
  | .insertImage _ => True
  | .save | .saveAs | .newWorkbook | .close | .quit => True
  | .start _ => True
  | _ => False

/--PRIMARY SPEC
LeanCalc's logic asks to read a file's contents only while opening or importing a file,
while inserting a PNG image (it reads the picture you choose), while saving (to check
whether the file on disk has changed), when New, Close or Quit first offer to save, or
when the app is started with a file. No other command ever asks to read a file, whatever
you type and whatever answers it receives. The promise is about what LeanCalc's own logic
requests; the window toolkit and the file converters it calls are outside it.
-/
def only_open_import_and_save_read_files : Prop :=
  ∀ (state : State) (command : _root_.Command) (answers : Array Answer) (path : String)
    (requested : Action.tell (.readFile path) ∈ (advance state command answers).2 ∨
      Action.ask (.readFile path) ∈ (advance state command answers).2),
    MayReadFile command

/-- Vocabulary for the next promise: the commands during which LeanCalc's logic may
hand a workbook or a file's contents to a file converter. -/
def MayUseConverter : _root_.Command → Prop
  | .openDialog | .openDocuments _ | .importODS | .exportODS | .save | .saveAs => True
  | .newWorkbook | .close | .quit => True
  | .start _ => True
  | _ => False

/-- Vocabulary: the two requests that hand data to a file converter. -/
def IsConversion (effect : Effect) : Prop :=
  (∃ extension contents, effect = .decodeForeign extension contents) ∨
  (∃ extension book active created, effect = .encodeForeign extension book active created)

/--PRIMARY SPEC
Your workbook is handed to a file converter, which is how it reaches Excel, OpenDocument
and Apple Numbers formats, only while opening a file, saving, or importing or exporting
ODS. That includes New, Close and Quit when they first offer to save, and starting the
app with a file. No other command ever hands data to a converter, whatever you type and
whatever answers it receives. What a converter then does is outside this promise.
-/
def converters_run_only_when_opening_or_saving : Prop :=
  ∀ (state : State) (command : _root_.Command) (answers : Array Answer) (effect : Effect)
    (requested : Action.tell effect ∈ (advance state command answers).2 ∨
      Action.ask effect ∈ (advance state command answers).2)
    (converts : IsConversion effect),
    MayUseConverter command

/-- Vocabulary for the next promise: the commands that may change which file the
workbook is tied to, and what LeanCalc remembers about that file. -/
def MayChangeFileRecord : _root_.Command → Prop
  | .openDialog | .openDocuments _ | .importODS | .save | .saveAs => True
  | .newWorkbook | .close | .quit => True
  | .start _ => True
  | _ => False

/--PRIMARY SPEC
Which file your workbook is tied to changes only when you open or import a file, save,
or start a new workbook, close or quit. No other command changes the file name that a
plain Save will write to, or what LeanCalc remembers about that file on disk, whatever
you type and whatever answers it receives. Starting the app is not covered.
-/
def only_file_commands_change_the_file_record : Prop :=
  ∀ (state : State) (command : _root_.Command) (answers : Array Answer)
    (other : ¬ MayChangeFileRecord command),
    (advance state command answers).1.file = state.file

end LeanCalcSpec
