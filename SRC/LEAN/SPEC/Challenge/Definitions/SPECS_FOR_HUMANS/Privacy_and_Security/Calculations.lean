import Challenge.Definitions.SPECS_FOR_HUMANS.Correctness.Arithmetic
import CODE.Command

/-!
# Privacy: calculation noninterference

Closed exact expressions cannot inspect workbook contents. This local result does not establish the application-wide file-writing or preferences policy.

These are user-facing promises, subject to the premises in each statement.
Their proofs live in PROOFS; supporting specs are kept in SECONDARY_SPECS.
See Requirements.txt in this folder for requested guarantees not yet proved.
-/

set_option linter.unusedVariables false
namespace LeanCalcSpec

/--PRIMARY SPEC
Once a formula has been read as arithmetic using only numbers, +, -, multiplication and
division, with no division by zero, its result does not depend on anything else in the
workbook: changing other cells or sheets cannot change it. The calculation limits must
allow it to finish.
-/
def plain_arithmetic_ignores_rest_of_workbook : Prop :=
  ∀ {e q depth cost} (h : Exact e q depth cost)
    (b₁ b₂ : Phase2.Book) (seen₁ seen₂ : List (Nat × Nat))
    (si₁ si₂ fuel budget : Nat) (hf : depth ≤ fuel) (hb : cost ≤ budget),
    (Phase2.evalExpr fuel b₁ seen₁ si₁ e).run budget =
    (Phase2.evalExpr fuel b₂ seen₂ si₂ e).run budget

end LeanCalcSpec
