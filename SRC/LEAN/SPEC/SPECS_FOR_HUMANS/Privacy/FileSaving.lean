import CODE.LeanCalc

/-!
# File-write safeguards

These contracts describe particular production save continuations. They do not assert that the whole app writes files only on explicit Save: operating-system behavior, diagnostics, other handlers and foreign-format converters are outside their scope.

These are user-facing promises, subject to the premises in each statement.
Their proofs live in PROOF; supporting specs are kept in SECONDARY_SPECS.
-/

-- Named premises make contracts readable even when their proof terms are unused.
set_option linter.unusedVariables false
namespace LeanCalcSpec

/-- Model of the action after the unsaved-changes prompt. The decomposition
specification connects this decision to the actual application handler. -/
def discardDecision (answer : String) : IO Bool :=
  if answer == "yes" then saveFile false else pure (answer == "no")

/--PRIMARY SPEC
If the final save check finds that the file’s contents or existence differ from what was
expected, it reports a conflict and writes nothing. -/
abbrev detected_conflict_no_write : Prop :=
  ∀ (path : String) (expected observed : Option ByteArray)
    (bytes : ByteArray) (h : observed ≠ expected),
    finishSave path expected observed bytes =
      (throw (IO.userError "File changed on disk. Use Save As to keep both versions.") : IO Bool)

/--PRIMARY SPEC
If preparing a .lcalc file fails its checks, that save step reports the error before
checking or writing any file on disk. -/
abbrev native_encoding_failure_no_write : Prop :=
  ∀ (m : Phase2.Model) (path message : String)
    (expected : Option ByteArray) (delimiter : Char) (ours : Bool)
    (ext : FileFormats.extension path = "lcalc")
    (failed : NativePersistence.encodeChecked m.book m.active = .error message),
    encodeThenSave m path expected delimiter ours = throw (IO.userError message)

/--PRIMARY SPEC
If no destination is selected, the save step reports that nothing was saved and takes no
further action. -/
abbrev cancelled_save_no_effects : Prop :=
  ∀ (old : String),
    saveToPath old "" = pure false

/--PRIMARY SPEC
After the unsaved-changes question, choosing No allows the pending action to continue
without saving. Any answer other than Yes or No cancels that action. These
response-handling steps perform no further file access or communication. -/
abbrev unsaved_prompt_no_save : Prop :=
  (∀ (answer : String) (hy : answer ≠ "yes") (hn : answer ≠ "no"),
      discardDecision answer = pure false) ∧
  (discardDecision "no" = pure true)

end LeanCalcSpec
