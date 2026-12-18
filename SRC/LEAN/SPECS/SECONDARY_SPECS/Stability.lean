import CODE.Command

/-!
# Supporting specifications: Stability

These are internal proof interfaces, not additional user-facing promises.
Users can read SPECS_FOR_HUMANS without reading this file.
The corresponding proof bodies and private tactic lemmas remain in PROOFS.
-/

set_option linter.unusedVariables false
namespace LeanCalcSpec

-- Budget-step identity used in compositional evaluator proofs.
/--SECONDARY SPEC
A tick with a positive work budget succeeds and subtracts exactly one.
-/
def tick_succ : Prop :=
  ∀ (budget : Nat),
    tick.run (budget+1) = .ok ((), budget)

-- Internal fact about how references are located; formerly listed as a primary promise.
/--SECONDARY SPEC
Whenever a cell reference is successfully located, both its sheet and its cell exist in
the workbook.
-/
def resolved_indices_bounded : Prop :=
  ∀ (b : Phase2.Book) (context si i : Nat) (r : Phase2.Ref)
    (h : Phase2.resolve b context r = .ok (si,i)),
    si < b.size ∧ i < b[si]!.cells.size

-- Internal bounds behaviour of sheet storage; formerly listed as a primary promise.
/--SECONDARY SPEC
An attempt to change a cell beyond the sheet’s last cell leaves the sheet unchanged.
-/
def write_outside : Prop :=
  ∀ (s : Sheet) (i : Nat) (v : String) (h : s.size ≤ i),
    s.setIfInBounds i v = s

-- Internal helper with no corresponding user action; formerly listed as a primary promise.
/--SECONDARY SPEC
Taking a section of a sheet produces no more cells than either the original sheet or the
requested section allows. If the section’s end is at or before its start, the result has
no cells.
-/
def extraction_bounds : Prop :=
  (∀ (s : Sheet) (first last : Nat),
      (s.extract first last).size ≤ s.size ∧
      (s.extract first last).size ≤ last-first) ∧
  (∀ (s : Sheet) (first last : Nat) (h : last ≤ first),
      (s.extract first last).size = 0)

-- Restates the definition of the cell-text check; it does not show the check is applied.
/--SECONDARY SPEC
The cell-text check accepts text exactly when it has at most 4,096 characters and contains
no null character (an invisible character used by some software to mark the end of text).
-/
def valid_cell_contract : Prop :=
  ∀ (s : String),
    Phase2.validCell s = true ↔ s.length ≤ 4096 ∧ s.contains '\u0000' = false

end LeanCalcSpec
