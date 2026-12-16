import Challenge.Definitions.SPECS_FOR_HUMANS.Correctness.Arithmetic
import CODE.LeanCalc

/-!
# Privacy: calculation noninterference

Closed exact expressions cannot inspect workbook contents. This local result does not establish the application-wide file-writing or preferences policy.

These are user-facing promises, subject to the premises in each statement.
Their proofs live in PROOF; supporting specs are kept in SECONDARY_SPECS.
See Requirements.txt in this folder for requested guarantees not yet proved.
-/

set_option linter.unusedVariables false
namespace LeanCalcSpec

/--PRIMARY SPEC
For arithmetic using only numbers, +, -, multiplication and division, with no division by
zero, changing the workbook, active sheet or previously followed cell references cannot
change the result or steps used, provided the calculation limits allow it to finish. -/
abbrev exact_workbook_noninterference : Prop :=
  ∀ {e q depth cost} (h : Exact e q depth cost)
    (b₁ b₂ : Phase2.Book) (seen₁ seen₂ : List (Nat × Nat))
    (si₁ si₂ fuel budget : Nat) (hf : depth ≤ fuel) (hb : cost ≤ budget),
    (Phase2.evalExpr fuel b₁ seen₁ si₁ e).run budget =
    (Phase2.evalExpr fuel b₂ seen₂ si₂ e).run budget

end LeanCalcSpec
