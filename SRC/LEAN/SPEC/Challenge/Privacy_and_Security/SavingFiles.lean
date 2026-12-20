import Challenge.Definitions.SPECS_FOR_HUMANS.Privacy_and_Security.SavingFiles

namespace LeanCalcProofs

/-- If the last check before saving finds that the file on disk is not what LeanCalc expected, the save stops there without writing the file. LeanCalc reports that the file changed on disk and suggests Save As. This applies when the contents differ and when the file has appeared or disappeared. -/
theorem detected_conflict_no_write : LeanCalcSpec.detected_conflict_no_write := sorry

/-- If LeanCalc's own check fails while saving a .lcalc file, the save stops at that point with an error message and writes nothing. The check tests whether the file would reopen as exactly the same workbook. -/
theorem failed_lcalc_check_writes_nothing : LeanCalcSpec.failed_lcalc_check_writes_nothing := sorry

/-- If you cancel the Save window without choosing where to save, the save step that follows stops at once. It reads no file, writes no file, shows no message and treats the save as not done. Earlier steps, such as finishing the cell you were typing in, are not covered. -/
theorem cancelled_save_no_effects : LeanCalcSpec.cancelled_save_no_effects := sorry

/-- When LeanCalc asks whether to save unsaved changes, the rule it follows when you answer Don't Save or Cancel does not save, read or write anything. Don't Save lets the command go on without saving. Cancel, or any other answer except Save, tells it to stop. A supporting proof, outside this promise, shows that LeanCalc's prompt uses exactly this rule. What the command then does is not covered. -/
theorem declining_save_prompt_saves_nothing : LeanCalcSpec.declining_save_prompt_saves_nothing := sorry

/-- When LeanCalc prepares a .lcalc file, your Undo and Redo history, the file's name and its folder make no difference to its contents. So the file keeps no earlier versions from your Undo history. That this step reads nothing else from the app is seen in its code, not proved. -/
theorem lcalc_file_holds_only_the_workbook : LeanCalcSpec.lcalc_file_holds_only_the_workbook := sorry

end LeanCalcProofs
