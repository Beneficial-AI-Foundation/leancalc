import CODE.LeanCalc

/-!
# 3. File-write safeguards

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
An empty selected save path returns false without performing any IO in saveToPath. -/
abbrev cancelled_save_no_effects : Prop :=
  ∀ (old : String),
    saveToPath old "" = pure false

/--PRIMARY SPEC
If the observed disk bytes differ from the expected bytes, the final save continuation raises a conflict error without writing. -/
abbrev detected_conflict_no_write : Prop :=
  ∀ (path : String) (expected observed : Option ByteArray)
    (bytes : ByteArray) (h : observed ≠ expected),
    finishSave path expected observed bytes =
      (throw (IO.userError "File changed on disk. Use Save As to keep both versions.") : IO Bool)

/--PRIMARY SPEC
A rejected native serialization raises its error before encodeThenSave can check or write the disk. -/
abbrev native_encoding_failure_no_write : Prop :=
  ∀ (m : Phase2.Model) (path message : String)
    (expected : Option ByteArray) (delimiter : Char) (ours : Bool)
    (ext : FileFormats.extension path = "lcalc")
    (failed : NativePersistence.encodeChecked m.book m.active = .error message),
    encodeThenSave m path expected delimiter ours = throw (IO.userError message)

/--PRIMARY SPEC
A post-prompt answer other than yes or no returns false without IO; this statement begins after the prompt. -/
abbrev cancel_prompt_no_effects : Prop :=
  ∀ (answer : String) (hy : answer ≠ "yes") (hn : answer ≠ "no"),
    discardDecision answer = pure false

/--PRIMARY SPEC
Choosing no at the unsaved-changes prompt returns true without invoking Save in the post-prompt continuation. -/
abbrev discard_prompt_no_save : Prop :=
  discardDecision "no" = pure true

end LeanCalcSpec
