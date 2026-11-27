import SPEC.Correctness
import CODE.LeanCalc

/-!
# 4. Calculation privacy and effect-free adapters

Closed arithmetic cannot inspect workbook contents, and the specified IO adapters only return values or errors. This is useful local evidence, not a whole-application network-privacy guarantee or a claim about native code, clipboard, rendering, or cloud volumes.

Each named Prop below is a specification; its matching theorem lives in PROOF.
-/

-- Named premises make contracts readable even when their proof terms are unused.
set_option linter.unusedVariables false
namespace LeanCalcSpec

/-- For a closed Exact expression and sufficient budgets, changing the workbook, current sheet or reference history cannot change its evaluation result. -/
abbrev exact_workbook_noninterference : Prop :=
  ∀ {e q depth cost} (h : Exact e q depth cost)
    (b₁ b₂ : Phase2.Book) (seen₁ seen₂ : List (Nat × Nat))
    (si₁ si₂ fuel budget : Nat) (hf : depth ≤ fuel) (hb : cost ≤ budget),
    (Phase2.evalExpr fuel b₁ seen₁ si₁ e).run budget =
    (Phase2.evalExpr fuel b₂ seen₂ si₂ e).run budget

/-- The IO adapter for a successful Exact evaluation is equal to returning the number with pure; it performs no IO primitives. -/
abbrev exact_io_no_effects : Prop :=
  ∀ {e q depth cost} (h : Exact e q depth cost)
    (b : Phase2.Book) (seen : List (Nat × Nat)) (si fuel budget : Nat)
    (hf : depth ≤ fuel) (hb : cost ≤ budget),
    unwrap ((Phase2.evalExpr fuel b seen si e).run' budget) =
      (pure (.number q) : IO Phase2.Value)

/-- The real cell-calculation adapter only returns the computed value or raises the computed error, without IO primitives in either branch. -/
abbrev calculation_adapter_is_effect_free : Prop :=
  ∀ (book : Phase2.Book) (sheet cell : Nat),
    unwrap (Phase2.cellValue book sheet cell) =
      match Phase2.cellValue book sheet cell with
      | .ok v => (pure v : IO Phase2.Value)
      | .error e => throw (IO.userError e)

/-- Given already supplied valid native bytes, the read adapter only returns the decoded workbook; this does not describe the earlier operating-system file read. -/
abbrev native_read_success_is_pure : Prop :=
  ∀ (path : String) (bytes : ByteArray) (book : Phase2.Book) (active : Nat)
    (ext : FileFormats.extension path = "lcalc")
    (decoded : NativePersistence.decodeBytes bytes = .ok (book,active)),
    FileFormats.read path bytes = pure ({book:=book,active:=active} : FileFormats.Opened)

/-- Given already supplied invalid native bytes, the read adapter only raises the decode error without further IO primitives. -/
abbrev native_read_error_is_effect_free : Prop :=
  ∀ (path : String) (bytes : ByteArray) (message : String)
    (ext : FileFormats.extension path = "lcalc")
    (decoded : NativePersistence.decodeBytes bytes = .error message),
    FileFormats.read path bytes = throw (IO.userError message)

end LeanCalcSpec
