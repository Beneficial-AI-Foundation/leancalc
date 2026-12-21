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
If LeanCalc cannot make sense of a .lcalc file you open, for example because it is
damaged, the part of LeanCalc that interprets its contents stops with an error and does
nothing else. That part reads no other file, writes no file and uses no network. It runs
after the file has been read, and this promise covers only that part.
-/
def native_read_error_is_effect_free : Prop :=
  ∀ (path : String) (bytes : ByteArray) (message : String)
    (ext : FileFormats.extension path = "lcalc")
    (decoded : NativePersistence.decodeBytes bytes = .error message),
    FileFormats.read path bytes = Engine.fail message

/--PRIMARY SPEC
If you cancel the Open window without choosing a file, LeanCalc does nothing more. It
reads and writes no file, draws nothing, and leaves your workbook, selection, clipboard
and file details as they were.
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
Once the app has started, LeanCalc's own logic asks for a file to be written only during
Save, Save As, Export PDF or another Export, New, Open, Import ODS, Close or Quit. No
other command ever does, whatever you type and whatever answers it receives. The last five
are included because they may first offer to save your changes. What the window toolkit
and the file converters do is not covered. Close and Quit also store the window's size,
outside this promise.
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
Once the app has started, LeanCalc's own logic asks to read a file's contents only during
Open, an Import command, Insert > PNG image, Save, Save As, New, Close or Quit. No other
command ever does, whatever you type and whatever answers it receives. New, Close and Quit
are included because they may first offer to save. What the window toolkit and the file
converters do is not covered.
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
Once the app has started, LeanCalc's own logic hands your workbook or file contents to the
Excel, OpenDocument and Numbers converters only during Open, Save, Save As, Import or
Export ODS, New, Close or Quit. No other command ever does, whatever you type and whatever
answers it receives. New, Close and Quit are included because they may first offer to
save. What a converter then does is not covered.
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
Apart from starting the app, which is not covered, the file your workbook is tied to can
change only when you use Open, Import ODS, Save, Save As, New, Close or Quit. No other
command changes which file a plain Save writes to, or what LeanCalc remembers about that
file, whatever you type and whatever answers it receives.
-/
def only_file_commands_change_the_file_record : Prop :=
  ∀ (state : State) (command : _root_.Command) (answers : Array Answer)
    (other : ¬ MayChangeFileRecord command),
    (advance state command answers).1.file = state.file

end LeanCalcSpec
