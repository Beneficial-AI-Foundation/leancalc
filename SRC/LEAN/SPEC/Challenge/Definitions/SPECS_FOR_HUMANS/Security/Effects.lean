import Challenge.Definitions.SPECS_FOR_HUMANS.Correctness.Arithmetic
import CODE.LeanCalc

/-!
# Security: effect-free calculation and decoding adapters

These specific adapters perform no IO primitives in the stated cases. Consequently they cannot themselves perform network IO or file reads/writes in the Lean IO model. This does not certify network isolation of the application, its native runtime, Tcl/Tk, the operating system or external converters.

These are user-facing promises, subject to the premises in each statement.
Their proofs live in PROOF; supporting specs are kept in SECONDARY_SPECS.
See Requirements.txt in this folder for requested guarantees not yet proved.
-/

set_option linter.unusedVariables false
namespace LeanCalcSpec

/--PRIMARY SPEC
The step that returns a cell’s calculated value or error does nothing else: it does not
access files or communicate outside the app. The same holds when returning the exact
answer to arithmetic using only numbers, +, -, multiplication and division, with no
division by zero and enough calculation allowance. -/
abbrev calculation_results_no_effects : Prop :=
  (∀ (book : Phase2.Book) (sheet cell : Nat),
      unwrap (Phase2.cellValue book sheet cell) =
        match Phase2.cellValue book sheet cell with
        | .ok v => (pure v : IO Phase2.Value)
        | .error e => throw (IO.userError e)) ∧
  (∀ {e q depth cost} (h : Exact e q depth cost)
      (b : Phase2.Book) (seen : List (Nat × Nat)) (si fuel budget : Nat)
      (hf : depth ≤ fuel) (hb : cost ≤ budget),
      unwrap ((Phase2.evalExpr fuel b seen si e).run' budget) =
        (pure (.number q) : IO Phase2.Value))

/--PRIMARY SPEC
When already-read .lcalc file data cannot be understood, the step that handles it reports
the error without accessing files or communicating outside the app. -/
abbrev native_read_error_is_effect_free : Prop :=
  ∀ (path : String) (bytes : ByteArray) (message : String)
    (ext : FileFormats.extension path = "lcalc")
    (decoded : NativePersistence.decodeBytes bytes = .error message),
    FileFormats.read path bytes = throw (IO.userError message)

end LeanCalcSpec
