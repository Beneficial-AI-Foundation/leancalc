import Challenge.Definitions.SPECS_FOR_HUMANS.Correctness.SavingAndReopening

namespace LeanCalcProofs

/-- A .lcalc file is only accepted for saving after LeanCalc has checked it. If such a file is later opened unchanged, you get back exactly the same sheet names and sizes, cell contents, cell and column formatting, inserted objects and active sheet. Disk failures, changes made to the file by other programs, the Undo history and screen settings are outside this promise. -/
theorem saved_lcalc_reopens_identically : LeanCalcSpec.saved_lcalc_reopens_identically := sorry

/-- The .lcalc save check reads the proposed file data back before accepting it. It rejects data that cannot be read, reporting the reason, or that changes any sheet name or size, stored cell content, cell or column formatting, inserted object, or the active sheet. -/
theorem lossy_lcalc_save_is_refused : LeanCalcSpec.lossy_lcalc_save_is_refused := sorry

/-- Text stored in the standard UTF-8 form (a common way of storing characters from any language) reads back exactly as it was. A .lcalc file that is not valid UTF-8 is rejected with an error rather than opened. -/
theorem native_text_preservation : LeanCalcSpec.native_text_preservation := sorry

end LeanCalcProofs
