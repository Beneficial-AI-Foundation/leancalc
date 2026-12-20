import Challenge.Definitions.SPECS_FOR_HUMANS.Correctness.Editing

namespace LeanCalcProofs

/-- LeanCalc's basic step for writing text into one cell of a sheet puts exactly that text there and changes no other cell. Every other cell on the sheet keeps its contents, and the sheet keeps its size. This is about what cells contain, not the results of formulas that refer to them. -/
theorem cell_write_integrity : LeanCalcSpec.cell_write_integrity := sorry

/-- If there is something to undo, LeanCalc's undo step followed straight away by its redo step gives back the workbook and the active sheet exactly as they were. Likewise, if there is something to redo, a redo step followed straight away by an undo step gives them back. This is about the undo and redo steps themselves, not the rest of the Undo and Redo commands, such as first storing text you are still typing. The selection and other screen settings are not covered. -/
theorem undo_redo_restore : LeanCalcSpec.undo_redo_restore := sorry

/-- When LeanCalc records an edit that changes the workbook, it empties the Redo list, so edits you undid earlier can no longer be redone. This is about the step that records an edit, not about Undo or Redo themselves. -/
theorem changed_edit_clears_redo : LeanCalcSpec.changed_edit_clears_redo := sorry

/-- When there is nothing to undo, LeanCalc's undo step leaves the workbook, the active sheet and the Undo and Redo lists exactly as they were. The same holds for the redo step when there is nothing to redo. This is about those steps themselves, not the rest of the Undo and Redo commands, such as first storing text you are still typing. The selection is not covered. -/
theorem empty_undo_redo : LeanCalcSpec.empty_undo_redo := sorry

/-- LeanCalc's step for making a blank grid of cells gives a grid in which every cell is empty, whatever its size. Add Sheet and New make their sheets another way and are not covered here. -/
theorem new_sheet_cells_are_empty : LeanCalcSpec.new_sheet_cells_are_empty := sorry

/-- When LeanCalc records an edit that changes the workbook, it adds exactly one Undo step, and one Undo straight after gives back the workbook and active sheet as they were just before the edit. Only the most recent 100 Undo steps are kept. This is about the step that records an edit. -/
theorem recorded_change_is_one_undo_step : LeanCalcSpec.recorded_change_is_one_undo_step := sorry

/-- Each of LeanCalc's main editing steps that succeeds and changes the workbook can be taken back with one Undo straight after that step, which gives back the workbook and active sheet exactly as they were. The steps change, clear, paste, fill, move or sort cells, insert or delete rows or columns, import a CSV file, or format cells or columns. They also add, rename or delete a sheet, add or remove a chart, image or other object, create or refresh a pivot table, and import custom functions. The only other case is a step that leaves the workbook and the Undo and Redo lists exactly as they were. A command can run several of these steps, and the promise is about each one. -/
theorem every_edit_can_be_undone : LeanCalcSpec.every_edit_can_be_undone := sorry

/-- The step that stores a cell's new contents changes nothing in the workbook except cells on the same sheet. The number of sheets and the active sheet stay the same, every other sheet is untouched, and every sheet keeps its name, cell formatting, column settings and inserted objects. Paste, Fill, Sort and other commands use other steps and are not covered. -/
theorem cell_edit_leaves_rest_of_workbook : LeanCalcSpec.cell_edit_leaves_rest_of_workbook := sorry

/-- The formatting step never changes what your cells contain. Changing cell formatting, such as number format, font, colour or bold, or a column's width or alignment, leaves every cell's contents, the sheet names, the inserted objects and the active sheet exactly as they were. This is about what is stored, not results calculated from it. It covers the formatting step itself, not the rest of the command, such as first storing text you are still typing. Conditional colours are not covered. -/
theorem formatting_keeps_contents : LeanCalcSpec.formatting_keeps_contents := sorry

/-- LeanCalc's starting state, before any command has run, has one sheet, with every cell empty and no cell formatting, column settings or inserted objects. There is nothing to undo or redo, nothing on LeanCalc's own clipboard, and the workbook is not yet linked to any file. -/
theorem new_session_starts_empty : LeanCalcSpec.new_session_starts_empty := sorry

/-- While every result stored for reuse matches a calculation from LeanCalc's working copy of the workbook, the value given for any cell within the sheet size limit matches one, and the stored results keep matching. Having no stored results always counts as matching. This does not prove that the stored results still match after an edit. In that working copy each formula has been worked out once. That those values are right is tested, not proved. -/
theorem reused_results_match_full_recalculation : LeanCalcSpec.reused_results_match_full_recalculation := sorry

/-- When you search for some text on the sheet in view, Find reports a cell whenever some cell's typed contents or calculated value contains that text. Every cell it reports does match. The calculated value is taken before number formatting, and upper and lower case are ignored for the letters A to Z only. -/
theorem find_misses_nothing : LeanCalcSpec.find_misses_nothing := sorry

/-- When you finish typing text of at most 4,096 characters into a cell, LeanCalc stores exactly that text there, provided the text has no invisible zero character and the result passes its validity check. The workbook then is exactly what you get by putting the text, unchanged, into that cell. The validity check includes any validation rule on the cell. The storing step itself leaves the selection and the file details as they were. A formula you are building while another sheet is on show is not covered. -/
theorem typed_text_is_stored_exactly : LeanCalcSpec.typed_text_is_stored_exactly := sorry

/-- Apart from New, Open, Import ODS, Close and starting the app, a command changes the workbook only by edits that one Undo takes back, by Undo or Redo, or by switching sheets. Those five can replace the whole workbook and are not covered. This holds whatever you type, choose or load. A command can take several of these steps. For example, storing text you are still typing can be a step of its own. Undoing a whole multi-step command is not covered. -/
theorem every_change_is_a_recorded_step : LeanCalcSpec.every_change_is_a_recorded_step := sorry

end LeanCalcProofs
