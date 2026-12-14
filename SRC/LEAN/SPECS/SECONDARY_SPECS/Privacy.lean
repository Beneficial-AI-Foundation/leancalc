import SPECS.SPECS_FOR_HUMANS.Correctness.Arithmetic
import CODE.Command

/-!
# Supporting specifications: Privacy

These are internal proof interfaces, not additional user-facing promises.
Users can read SPECS_FOR_HUMANS without reading this file.
The corresponding proof bodies and private tactic lemmas remain in PROOFS.
-/

set_option linter.unusedVariables false
namespace LeanCalcSpec

-- Successful-reader identity used to connect accepted serialized bytes to the public read path.
/--SECONDARY SPEC
Given already supplied valid native bytes, the read adapter only returns the decoded workbook; this does not describe the earlier operating-system file read.
-/
def native_read_success_is_pure : Prop :=
  ∀ (path : String) (bytes : ByteArray) (book : Phase2.Book) (active : Nat)
    (ext : FileFormats.extension path = "lcalc")
    (decoded : NativePersistence.decodeBytes bytes = .ok (book,active)),
    FileFormats.read path bytes = pure ({book:=book,active:=active} : FileFormats.Opened)

-- Holds by unfolding a helper definition, so it promises a user nothing; kept as a proof interface.
/--SECONDARY SPEC
The step that returns a cell’s calculated value or error does nothing else: it does not
access files or communicate outside the app. The same holds when returning the exact
answer to arithmetic using only numbers, +, -, multiplication and division, with no
division by zero and enough calculation allowance.
-/
def calculation_results_no_effects : Prop :=
  (∀ (book : Phase2.Book) (sheet cell : Nat),
      unwrap (Phase2.cellValue book sheet cell) =
        match Phase2.cellValue book sheet cell with
        | .ok v => (pure v : Engine Phase2.Value)
        | .error e => Engine.fail e) ∧
  (∀ {e q depth cost} (h : Exact e q depth cost)
      (b : Phase2.Book) (seen : List (Nat × Nat)) (si fuel budget : Nat)
      (hf : depth ≤ fuel) (hb : cost ≤ budget),
      unwrap ((Phase2.evalExpr fuel b seen si e).run' budget) =
        (pure (.number q) : Engine Phase2.Value))

end LeanCalcSpec
