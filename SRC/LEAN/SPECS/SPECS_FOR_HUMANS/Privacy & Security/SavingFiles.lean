import CODE.Command

/-!
# File-write safeguards

These contracts describe particular production save continuations. They do not assert that the whole app writes files only on explicit Save: operating-system behavior, diagnostics, other handlers and foreign-format converters are outside their scope.

These are user-facing promises, subject to the premises in each statement.
Their proofs live in PROOFS; supporting specs are kept in SECONDARY_SPECS.
-/

-- Named premises make contracts readable even when their proof terms are unused.
set_option linter.unusedVariables false
namespace LeanCalcSpec

/-- Model of the action after the unsaved-changes prompt. The decomposition
specification connects this decision to the actual application handler. -/
def discardDecision (answer : String) : Engine Bool :=
  if answer == "yes" then saveFile false else pure (answer == "no")

/--PRIMARY SPEC
If the final save check finds that the file’s contents or existence differ from what was
expected, it reports a conflict and writes nothing.
-/
def detected_conflict_no_write : Prop :=
  ∀ (path : String) (expected observed : Option ByteArray)
    (bytes : ByteArray) (h : observed ≠ expected),
    finishSave path expected observed bytes =
      (Engine.fail "File changed on disk. Use Save As to keep both versions." : Engine Bool)

/--PRIMARY SPEC
If LeanCalc's own check of a .lcalc file fails while saving, the save stops with an error
message before any file on disk is looked at or written.
-/
def failed_lcalc_check_writes_nothing : Prop :=
  ∀ (m : Phase2.Model) (path message : String)
    (expected : Option ByteArray) (delimiter : Char) (ours : Bool)
    (ext : FileFormats.extension path = "lcalc")
    (failed : NativePersistence.encodeChecked m.book m.active = .error message),
    encodeThenSave m path expected delimiter ours = Engine.fail message

/--PRIMARY SPEC
If no destination is selected, the save step reports that nothing was saved and takes no
further action.
-/
def cancelled_save_no_effects : Prop :=
  ∀ (old : String),
    saveToPath old "" = pure false

/--PRIMARY SPEC
When LeanCalc asks whether to save unsaved changes, answering No lets you go on without
saving, and any answer other than Yes or No (such as Cancel) stops what you were doing. In
both cases, handling your answer touches no file and sends nothing.
-/
def declining_save_prompt_saves_nothing : Prop :=
  (∀ (answer : String) (hy : answer ≠ "yes") (hn : answer ≠ "no"),
      discardDecision answer = pure false) ∧
  (discardDecision "no" = pure true)

/--PRIMARY SPEC
The contents of a saved .lcalc file depend only on the workbook and its active sheet. Two
saves of the same workbook give identical contents whatever the Undo and Redo history,
whatever the file is called and wherever it is saved. So the file cannot contain earlier
versions of your work, the clipboard, or the name of a folder on your computer.
-/
def lcalc_file_holds_only_the_workbook : Prop :=
  ∀ (first second : Phase2.Model) (firstPath secondPath : String)
    (firstDelimiter secondDelimiter : Char) (firstCreated secondCreated : Bool)
    (firstNative : FileFormats.extension firstPath = "lcalc")
    (secondNative : FileFormats.extension secondPath = "lcalc")
    (sameWorkbook : first.toSnapshot = second.toSnapshot),
    FileFormats.bytes first firstPath firstDelimiter firstCreated =
      FileFormats.bytes second secondPath secondDelimiter secondCreated

end LeanCalcSpec
