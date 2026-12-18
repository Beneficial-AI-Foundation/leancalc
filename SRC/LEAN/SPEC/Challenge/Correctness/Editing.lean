import Challenge.Definitions.SPECS_FOR_HUMANS.Correctness.Editing

namespace LeanCalcProofs

/-- Changing an existing cell stores exactly the supplied contents. Changing any cell leaves every other cell’s stored contents on that sheet and the sheet’s size unchanged. This concerns stored entries, not the displayed results of formulas that depend on them. -/
theorem cell_write_integrity : LeanCalcSpec.cell_write_integrity := sorry

/-- If an undo is available, Undo followed immediately by Redo restores the workbook and active sheet. Likewise, an available Redo followed immediately by Undo restores them. This concerns the workbook and active sheet, not every editing or screen setting. -/
theorem undo_redo_restore : LeanCalcSpec.undo_redo_restore := sorry

/-- Changing the workbook clears the previous Redo choices, so previously undone edits cannot be reapplied through Redo. -/
theorem changed_edit_clears_redo : LeanCalcSpec.changed_edit_clears_redo := sorry

/-- If there is nothing to undo, Undo changes nothing in the stored workbook or editing state. The same applies to Redo when there is nothing to redo. -/
theorem empty_undo_redo : LeanCalcSpec.empty_undo_redo := sorry

/-- Every cell of a new blank sheet is empty. -/
theorem new_sheet_cells_are_empty : LeanCalcSpec.new_sheet_cells_are_empty := sorry

/-- When a change to the workbook is recorded, exactly one Undo step is added, holding the workbook and active sheet as they were just before, and one Undo then restores them. Only the most recent 100 steps are kept. This concerns the step that records a change. -/
theorem recorded_change_is_one_undo_step : LeanCalcSpec.recorded_change_is_one_undo_step := sorry

/-- Each editing operation can be taken back with one Undo, which restores the workbook and active sheet exactly as they were before it. The operations are: changing a cell, clearing cells, pasting, filling down or right, moving cells, inserting or deleting a row or column, importing CSV, sorting, formatting cells, changing a column setting, adding, renaming or deleting a sheet, adding or removing an object, creating or refreshing a pivot table, and importing custom functions. The only exception is an operation that alters nothing in the workbook, which also leaves the history untouched. A menu command may combine several of these operations; this promise is about each one. -/
theorem every_edit_can_be_undone : LeanCalcSpec.every_edit_can_be_undone := sorry

/-- Changing a cell leaves the rest of the workbook alone: the number of sheets and the active sheet stay the same, every other sheet is untouched, and on the changed sheet the name, cell formatting, column settings and inserted objects stay the same. -/
theorem cell_edit_leaves_rest_of_workbook : LeanCalcSpec.cell_edit_leaves_rest_of_workbook := sorry

/-- Formatting changes only how cells look. Changing a number format, font, colour, bold, italic, text layout, column width or alignment leaves the contents of every cell, the sheet names, the inserted objects and the active sheet exactly as they were. This concerns what is stored, not a proof about what is then calculated from it. -/
theorem formatting_keeps_contents : LeanCalcSpec.formatting_keeps_contents := sorry

/-- LeanCalc starts with one empty, unformatted sheet: every cell is empty, there is no cell formatting, column setting or inserted object, nothing to undo or redo, nothing on LeanCalc's own clipboard, and no file location. -/
theorem new_session_starts_empty : LeanCalcSpec.new_session_starts_empty := sorry

/-- Reusing stored results never shows a stale value, as long as the stored results are fresh. When every stored result equals what a full recalculation would give, the result shown for any cell also equals a full recalculation, and the stored results stay fresh afterwards. A store with no results in it, which is what LeanCalc starts from after opening a file or defining a function, is always fresh. Not proved here: that the stored results are still fresh after an edit, which is the step that decides which results to throw away. The full recalculation meant here reads LeanCalc's own copy of the workbook, in which each formula has been calculated once, in dependency order, and its result noted for the formulas that use it. That the noted results are right is tested, not proved. -/
theorem reused_results_match_full_recalculation : LeanCalcSpec.reused_results_match_full_recalculation := sorry

/-- Find misses nothing. A cell matches when its stored contents or what it shows contains the search text, ignoring upper and lower case. Whenever Find reports a cell, that cell is on the sheet and matches. Whenever Find reports nothing, either the search text is empty or no cell on the sheet matches. Find looks at every cell of the sheet, starting just after the current one and wrapping round. -/
theorem find_misses_nothing : LeanCalcSpec.find_misses_nothing := sorry

/-- What you type is what is stored. When the text you typed is at most 4,096 characters, has no NUL character, and the resulting workbook passes the validity check, storing it succeeds and the workbook becomes exactly the result of putting that text, unchanged, into the selected cell. The selection and the file record are not touched. (By `cell_write_integrity`, the selected cell then holds exactly the typed text.) This is about typing into a cell on the sheet in view. A formula that is still open while another sheet is on show, so that cells there can be picked, is stored in the cell it was started in. -/
theorem typed_text_is_stored_exactly : LeanCalcSpec.typed_text_is_stored_exactly := sorry

/-- Every change to the workbook is recorded. Apart from New, Open, Import ODS, Close and starting the app, which replace the whole workbook, no command ever changes the workbook except by a sequence of permitted steps: an editing step that one Undo takes back, an Undo, a Redo, or a switch to another sheet. This holds for all other commands, whatever you type and whatever answers they receive. A command may take more than one step: text you are still typing is stored first, as a step of its own, before the command acts. -/
theorem every_change_is_a_recorded_step : LeanCalcSpec.every_change_is_a_recorded_step := sorry

end LeanCalcProofs
