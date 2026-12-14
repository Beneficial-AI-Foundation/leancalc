import Challenge.Definitions.SPECS_FOR_HUMANS.Privacy_and_Security.SavingFiles

namespace LeanCalcProofs

/-- If the final save check finds that the file’s contents or existence differ from what was expected, it reports a conflict and writes nothing. -/
theorem detected_conflict_no_write : LeanCalcSpec.detected_conflict_no_write := sorry

/-- If LeanCalc's own check of a .lcalc file fails while saving, the save stops with an error message before any file on disk is looked at or written. -/
theorem failed_lcalc_check_writes_nothing : LeanCalcSpec.failed_lcalc_check_writes_nothing := sorry

/-- If no destination is selected, the save step reports that nothing was saved and takes no further action. -/
theorem cancelled_save_no_effects : LeanCalcSpec.cancelled_save_no_effects := sorry

/-- When LeanCalc asks whether to save unsaved changes, answering No lets you go on without saving, and any answer other than Yes or No (such as Cancel) stops what you were doing. In both cases, handling your answer touches no file and sends nothing. -/
theorem declining_save_prompt_saves_nothing : LeanCalcSpec.declining_save_prompt_saves_nothing := sorry

/-- The contents of a saved .lcalc file depend only on the workbook and its active sheet. Two saves of the same workbook give identical contents whatever the Undo and Redo history, whatever the file is called and wherever it is saved. So the file cannot contain earlier versions of your work, the clipboard, or the name of a folder on your computer. -/
theorem lcalc_file_holds_only_the_workbook : LeanCalcSpec.lcalc_file_holds_only_the_workbook := sorry

end LeanCalcProofs
