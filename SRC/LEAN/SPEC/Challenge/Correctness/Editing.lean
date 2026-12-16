import Challenge.Definitions.SPECS_FOR_HUMANS.Correctness.Editing

namespace LeanCalcProofs

/-- Changing an existing cell stores exactly the supplied contents. Changing any cell leaves every other cell’s stored contents and the sheet’s size unchanged. This concerns stored entries, not the displayed results of formulas that depend on them. -/
theorem cell_write_integrity : LeanCalcSpec.cell_write_integrity := sorry

/-- If an undo is available, Undo followed immediately by Redo restores the workbook and active sheet. Likewise, an available Redo followed immediately by Undo restores them. This concerns the workbook and active sheet, not every editing or screen setting. -/
theorem undo_redo_restore : LeanCalcSpec.undo_redo_restore := sorry

/-- Changing the workbook clears the previous Redo choices, so previously undone edits cannot be reapplied through Redo. -/
theorem changed_edit_clears_redo : LeanCalcSpec.changed_edit_clears_redo := sorry

/-- If there is nothing to undo, Undo changes nothing in the stored workbook or editing state. The same applies to Redo when there is nothing to redo. -/
theorem empty_undo_redo : LeanCalcSpec.empty_undo_redo := sorry

/-- Every cell read from a newly created blank sheet returns empty text. -/
theorem blank_read : LeanCalcSpec.blank_read := sorry

/-- When the app expands its compact sheet storage into a list with an entry for every cell, the number of cells stays unchanged. -/
theorem dense_size : LeanCalcSpec.dense_size := sorry

end LeanCalcProofs
