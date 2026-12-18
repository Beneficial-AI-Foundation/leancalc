import Challenge.Definitions.SPECS_FOR_HUMANS.Stability.LimitsAndErrors

namespace LeanCalcProofs

/-- LeanCalc limits how deeply nested and how long a calculation may be. When either limit is used up, the calculation stops and reports #LIMIT! instead of continuing. -/
theorem exhausted_limits_report_limit_error : LeanCalcSpec.exhausted_limits_report_limit_error := sorry

/-- If a calculation comes back to a cell it is already in the middle of calculating, it reports #CYCLE! (the cell depends on itself, directly or through other cells), provided the calculation limits have not already run out. -/
theorem circular_reference_reports_cycle : LeanCalcSpec.circular_reference_reports_cycle := sorry

/-- If LeanCalc is asked to calculate a cell position that does not exist (a sheet number past the last sheet, or a cell past the end of its sheet), the result is #REF! (invalid cell reference), provided the calculation limits have not already run out. This is about cell positions inside the app; it does not cover how a reference typed in a formula is looked up. -/
theorem nonexistent_cell_reports_ref_error : LeanCalcSpec.nonexistent_cell_reports_ref_error := sorry

/-- Dividing by zero reports #DIV/0! when both sides have successfully calculated as numbers. MOD and QUOTIENT also report #DIV/0! for a zero second number, as does raising zero to a negative power, such as 0^-1. #DIV/0! means division by zero. -/
theorem division_zero_errors : LeanCalcSpec.division_zero_errors := sorry

/-- ABS requires one number and MOD requires two. Supplying any other number of numeric inputs reports #VALUE! (invalid input). -/
theorem abs_and_mod_reject_wrong_input_count : LeanCalcSpec.abs_and_mod_reject_wrong_input_count := sorry

/-- ROUND reports #NUM! (invalid number) if the number of decimal places asked for, ignoring any fraction, is more than 100 or less than -100. For example, 100.9 counts as 100 and is allowed. -/
theorem round_rejects_over_100_places : LeanCalcSpec.round_rejects_over_100_places := sorry

/-- FACT, which multiplies the whole numbers from 1 up to a chosen number, reports #NUM! (invalid number) for an input below 0 or above 170. -/
theorem fact_rejects_out_of_range_input : LeanCalcSpec.fact_rejects_out_of_range_input := sorry

/-- LOG with two numbers asks what power of the second number (the base) gives the first. It reports #NUM! (invalid number) if either number is zero or negative, or if the base is 1. -/
theorem log_rejects_invalid_inputs : LeanCalcSpec.log_rejects_invalid_inputs := sorry

/-- VAR.S, which measures how spread out a sample’s numbers are, reports #DIV/0! if given fewer than two numbers. -/
theorem sample_variance_too_small : LeanCalcSpec.sample_variance_too_small := sorry

/-- Moving one cell at a time (up, down, left, right, next or previous) from a cell inside the sheet always lands on a cell inside the sheet. This assumes the sheet is made of complete 26-column rows. Jumping with the mouse, Go To or Cmd-arrow is not covered. -/
theorem single_step_moves_stay_inside_sheet : LeanCalcSpec.single_step_moves_stay_inside_sheet := sorry

/-- After a change to the workbook, Undo stores at most 100 earlier workbook states. -/
theorem undo_keeps_at_most_100_states : LeanCalcSpec.undo_keeps_at_most_100_states := sorry

/-- If LeanCalc refuses a command, for example a paste that does not fit or a file that cannot be opened, everything it remembers stays exactly as it was: the workbook, the Undo history, the selection, the file location and the unsaved-changes mark. All it does is show the message. This holds for every command, whether it is refused at once or after a question such as a file window. Anything already written to disk earlier in the same command is not undone. -/
theorem refused_command_changes_nothing : LeanCalcSpec.refused_command_changes_nothing := sorry

/-- While a command is waiting for an answer from outside, such as a name chosen in a file window, nothing LeanCalc remembers changes except its note of the question it is waiting on. A command therefore changes the workbook once, when it finishes, and never halfway. -/
theorem waiting_command_changes_nothing : LeanCalcSpec.waiting_command_changes_nothing := sorry

/-- An entry that is too long is refused whole, never shortened. If the text you typed into a cell is over 4,096 characters, the command that would store it is refused with a message. If anything you paste has a cell over 4,096 characters, the whole paste is refused. (By `refused_command_changes_nothing`, a refused command changes nothing.) -/
theorem overlong_entry_is_refused_not_cut : LeanCalcSpec.overlong_entry_is_refused_not_cut := sorry

/-- Twelve kinds of change always leave a workbook that passes LeanCalc's complete validity check, or else are refused: paste (two forms), cut-and-paste move, CSV import, sort, renaming and deleting a sheet, adding and removing an object, creating and refreshing a pivot table, and importing functions. Not covered: typing into a cell, clearing, formatting, fill, adding a sheet, and inserting or deleting rows and columns. -/
theorem checked_changes_leave_a_valid_workbook : LeanCalcSpec.checked_changes_leave_a_valid_workbook := sorry

/-- A save that fails or is cancelled is not recorded as saved. If writing the file fails, the step that would record the save is refused with the failure message before it records anything. If you cancel the Save window, the save step ends having changed nothing. (By `refused_command_changes_nothing`, a refused command changes nothing, so the unsaved-changes mark stays.) -/
theorem failed_or_cancelled_save_is_not_recorded : LeanCalcSpec.failed_or_cancelled_save_is_not_recorded := sorry

/-- The workbook stays valid. If the workbook and every version kept for Undo and Redo pass LeanCalc's complete validity check (1 to 32 sheets with distinct valid names; valid objects, formats, column settings and validation rules), then they still do after any command, whatever you type and whatever answers the command receives. Eleven commands are not covered: New, Open, Import ODS, Close and starting the app, which replace the workbook, and Add Sheet, Fill, Paste and enlarging the sheet, whose last step is not followed by the check. -/
theorem checked_commands_keep_the_workbook_valid : LeanCalcSpec.checked_commands_keep_the_workbook_valid := sorry

end LeanCalcProofs
