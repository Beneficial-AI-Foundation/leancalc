import Challenge.Definitions.SPECS_FOR_HUMANS.Correctness.Persistence

namespace LeanCalcProofs

/-- If .lcalc data passes the save checks and is later read back unchanged, interpreting that data restores the sheet names and sizes, stored cell contents, cell and column formatting, inserted objects and active sheet exactly. The app’s .lcalc reader also restores these items from the accepted data. Disk reliability, file location, Undo history and other screen settings are outside this promise. -/
theorem native_file_roundtrip : LeanCalcSpec.native_file_roundtrip := sorry

/-- The .lcalc save check reads the proposed file data back before accepting it. It rejects data that cannot be read, reporting the reason, or that changes any sheet name or size, stored cell content, cell or column formatting, inserted object, or the active sheet. -/
theorem native_save_verification : LeanCalcSpec.native_save_verification := sorry

/-- Converting text to UTF-8 (a standard way of storing text characters as numbers) and back preserves it exactly, including characters from different languages. The .lcalc reader reports an error if supplied data does not follow UTF-8’s rules. -/
theorem native_text_preservation : LeanCalcSpec.native_text_preservation := sorry

end LeanCalcProofs
