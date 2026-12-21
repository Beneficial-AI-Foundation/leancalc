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
If the last check before saving finds that the file on disk is not what LeanCalc expected,
the save stops there without writing the file. LeanCalc reports that the file changed on
disk and suggests Save As. This applies when the contents differ and when the file has
appeared or disappeared.
-/
def detected_conflict_no_write : Prop :=
  ∀ (path : String) (expected observed : Option ByteArray)
    (bytes : ByteArray) (h : observed ≠ expected),
    finishSave path expected observed bytes =
      (Engine.fail "File changed on disk. Use Save As to keep both versions." : Engine Bool)

/--PRIMARY SPEC
If LeanCalc's own check fails while saving a .lcalc file, the save stops at that point
with an error message and writes nothing. The check tests whether the file would reopen as
exactly the same workbook.
-/
def failed_lcalc_check_writes_nothing : Prop :=
  ∀ (m : Phase2.Model) (path message : String)
    (expected : Option ByteArray) (delimiter : Char) (ours : Bool)
    (ext : FileFormats.extension path = "lcalc")
    (failed : NativePersistence.encodeChecked m.book m.active = .error message),
    encodeThenSave m path expected delimiter ours = Engine.fail message

/--PRIMARY SPEC
If you cancel the Save window without choosing where to save, the save step that follows
stops at once. It reads no file, writes no file, shows no message and treats the save as
not done. Earlier steps, such as finishing the cell you were typing in, are not covered.
-/
def cancelled_save_no_effects : Prop :=
  ∀ (old : String),
    saveToPath old "" = pure false

/--PRIMARY SPEC
When LeanCalc asks whether to save unsaved changes, the rule it follows when you answer
Don't Save or Cancel does not save, read or write anything. Don't Save lets the command go
on without saving. Cancel, or any other answer except Save, tells it to stop. A supporting
proof, outside this promise, shows that LeanCalc's prompt uses exactly this rule. What the
command then does is not covered.
-/
def declining_save_prompt_saves_nothing : Prop :=
  (∀ (answer : String) (hy : answer ≠ "yes") (hn : answer ≠ "no"),
      discardDecision answer = pure false) ∧
  (discardDecision "no" = pure true)

/--PRIMARY SPEC
When LeanCalc prepares a .lcalc file, your Undo and Redo history, the file's name and its
folder make no difference to its contents. So the file keeps no earlier versions from your
Undo history. That this step reads nothing else from the app is seen in its code, not
proved.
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
