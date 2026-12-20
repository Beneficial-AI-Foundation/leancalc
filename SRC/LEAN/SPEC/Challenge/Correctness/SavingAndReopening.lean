import Challenge.Definitions.SPECS_FOR_HUMANS.Correctness.SavingAndReopening

namespace LeanCalcProofs

/-- When LeanCalc's .lcalc save check accepts a workbook's file data, reading that data back unchanged gives exactly the same sheet names and sizes, cell contents, cell and column formatting, inserted objects and active sheet. The proof covers the file data that LeanCalc's save check accepts and the file reader that Open uses, not the Save and Open commands as a whole. The Undo history, screen settings, disk failures and changes made to the file by other programs are outside this promise. -/
theorem saved_lcalc_reopens_identically : LeanCalcSpec.saved_lcalc_reopens_identically := sorry

/-- LeanCalc's save check for .lcalc files refuses file data that would not read back the same as your workbook. If the data cannot be read back, the check fails and gives the reason. If a sheet name or size, a cell's contents, cell or column formatting, an inserted object or the active sheet would come back different, the check fails with a message that information would be lost. -/
theorem lossy_lcalc_save_is_refused : LeanCalcSpec.lossy_lcalc_save_is_refused := sorry

/-- Text in any language converts to UTF-8, the standard character encoding that .lcalc files use, and back again without any change. LeanCalc's .lcalc reader rejects a file that is not valid UTF-8 with an error instead of reading it. -/
theorem native_text_preservation : LeanCalcSpec.native_text_preservation := sorry

end LeanCalcProofs
