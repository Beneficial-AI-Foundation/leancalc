import CODE.Phase2

/-!
# 6. Editing integrity and undo/redo

These contracts protect cell contents and recorded workbook snapshots. Undo/redo equalities concern the snapshot, including the active sheet, rather than every internal history or UI field.

These are user-facing promises, subject to the premises in each statement.
Their proofs live in PROOF; supporting specs are kept in SECONDARY_SPECS.
-/

-- Named premises make contracts readable even when their proof terms are unused.
set_option linter.unusedVariables false
namespace LeanCalcSpec

/--PRIMARY SPEC
Every read from a newly created blank sheet returns an empty string. -/
abbrev blank_read : Prop :=
  ∀ (size i : Nat),
    (Sheet.blank size).get i = ""

/--PRIMARY SPEC
Writing a cell never changes the sheet's declared size. -/
abbrev write_size : Prop :=
  ∀ (s : Sheet) (i : Nat) (v : String),
    (s.setIfInBounds i v).size = s.size

/--PRIMARY SPEC
Reading a valid cell immediately after writing it returns the value written. -/
abbrev read_write : Prop :=
  ∀ (s : Sheet) (i : Nat) (v : String) (h : i < s.size),
    (s.setIfInBounds i v).get i = v

/--PRIMARY SPEC
Writing one cell leaves every other cell's value unchanged. -/
abbrev read_other : Prop :=
  ∀ (s : Sheet) (i j : Nat) (v : String) (h : j ≠ i),
    (s.setIfInBounds i v).get j = s.get j

/--PRIMARY SPEC
Converting sparse sheet storage to an array preserves the declared number of cells. -/
abbrev dense_size : Prop :=
  ∀ (s : Sheet),
    s.toArray.size = s.size

/--PRIMARY SPEC
Undo with an empty undo history leaves the entire model unchanged. -/
abbrev undo_empty : Prop :=
  ∀ (m : Phase2.Model) (h : m.undo = []),
    Phase2.undoModel m = m

/--PRIMARY SPEC
Redo with an empty redo history leaves the entire model unchanged. -/
abbrev redo_empty : Prop :=
  ∀ (m : Phase2.Model) (h : m.redo = []),
    Phase2.redoModel m = m

/--PRIMARY SPEC
When undo history is nonempty, Undo followed by Redo restores the original workbook snapshot and active sheet. -/
abbrev undo_then_redo_snapshot : Prop :=
  ∀ (m : Phase2.Model) (s : Phase2.Snapshot)
    (rest : List Phase2.Snapshot) (h : m.undo = s::rest),
    (Phase2.redoModel (Phase2.undoModel m)).toSnapshot = m.toSnapshot

/--PRIMARY SPEC
When redo history is nonempty, Redo followed by Undo restores the original workbook snapshot and active sheet. -/
abbrev redo_then_undo_snapshot : Prop :=
  ∀ (m : Phase2.Model) (s : Phase2.Snapshot)
    (rest : List Phase2.Snapshot) (h : m.redo = s::rest),
    (Phase2.undoModel (Phase2.redoModel m)).toSnapshot = m.toSnapshot

/--PRIMARY SPEC
A real workbook change clears the redo history so an abandoned future cannot be replayed. -/
abbrev changed_edit_clears_redo : Prop :=
  ∀ (m : Phase2.Model) (b : Phase2.Book) (active : Nat)
    (h : (b == m.book) = false),
    (Phase2.updateBook m b active).redo = []

/--PRIMARY SPEC
After a real workbook change, the stored undo history contains at most 100 snapshots. -/
abbrev changed_edit_history_bound : Prop :=
  ∀ (m : Phase2.Model) (b : Phase2.Book) (active : Nat)
    (h : (b == m.book) = false),
    (Phase2.updateBook m b active).undo.length ≤ 100

end LeanCalcSpec
