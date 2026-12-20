import Challenge.Definitions.SPECS_FOR_HUMANS.Stability.LimitsAndErrors

namespace LeanCalcProofs

/-- When a calculation reaches its limit on nesting or on steps, its next step reports #LIMIT! instead of going on. Nesting grows with each formula part inside another and each cell that refers on to another cell. -/
theorem exhausted_limits_report_limit_error : LeanCalcSpec.exhausted_limits_report_limit_error := sorry

/-- Unless its limits have already run out, when a calculation comes back to a cell it is still working out, that step reports #CYCLE!. That cell depends on itself, directly or through other cells. -/
theorem circular_reference_reports_cycle : LeanCalcSpec.circular_reference_reports_cycle := sorry

/-- Unless its limits have already run out, a calculation step that asks for a cell that does not exist reports #REF!. Either its sheet is missing or the cell lies past the end of its sheet. This is about LeanCalc's own cell positions, not about how a reference typed in a formula is looked up. -/
theorem nonexistent_cell_reports_ref_error : LeanCalcSpec.nonexistent_cell_reports_ref_error := sorry

/-- Dividing by zero reports #DIV/0! once both sides of the division have been calculated as numbers. MOD(number, 0) and QUOTIENT(number, 0) also report #DIV/0!, and so does raising 0 to a negative power, such as 0^-1. -/
theorem division_zero_errors : LeanCalcSpec.division_zero_errors := sorry

/-- ABS and MOD report #VALUE! when given the wrong count of numbers. ABS needs exactly one and MOD exactly two. -/
theorem abs_and_mod_reject_wrong_input_count : LeanCalcSpec.abs_and_mod_reject_wrong_input_count := sorry

/-- ROUND reports #NUM! when the number of decimal places asked for, with any fraction dropped, is above 100 or below -100. For example, 101.9 counts as 101. -/
theorem round_rejects_over_100_places : LeanCalcSpec.round_rejects_over_100_places := sorry

/-- FACT, the factorial function, reports #NUM! for a number below 0 or above 170. -/
theorem fact_rejects_out_of_range_input : LeanCalcSpec.fact_rejects_out_of_range_input := sorry

/-- LOG(number, base) reports #NUM! if the number or the base is zero or negative, or if the base is 1. LOG with only one number is not covered. -/
theorem log_rejects_invalid_inputs : LeanCalcSpec.log_rejects_invalid_inputs := sorry

/-- VAR.S, the sample variance, reports #DIV/0! when given fewer than two numbers. -/
theorem sample_variance_too_small : LeanCalcSpec.sample_variance_too_small := sorry

/-- On a sheet made of whole rows of 26 columns, moving one cell up, down, left, right, to the next cell or to the previous cell, starting inside the sheet, always lands inside the sheet. The arrow keys, Tab and Shift-Tab use these moves, but that link is not proved. Enter, clicking, Go To and Cmd-arrow jumps are not covered. -/
theorem single_step_moves_stay_inside_sheet : LeanCalcSpec.single_step_moves_stay_inside_sheet := sorry

/-- When LeanCalc records a change to the workbook, it keeps at most 100 earlier versions for Undo. What Redo does to the Undo list is not covered. -/
theorem undo_keeps_at_most_100_states : LeanCalcSpec.undo_keeps_at_most_100_states := sorry

/-- When LeanCalc refuses a command, such as a paste that does not fit or a file that cannot be opened, the refusal only shows the message, but earlier steps of that command are not undone. Such earlier steps can include writing a file. The workbook, Undo history, selection, file location and unsaved-changes mark stay exactly as they were. This holds for every command, refused at once or after a question such as a file window. -/
theorem refused_command_changes_nothing : LeanCalcSpec.refused_command_changes_nothing := sorry

/-- While a command waits for an answer from outside, such as the name you choose in a file window, LeanCalc changes nothing it remembers except a note of the unfinished command. So the open workbook is never left half changed while a command waits. The window can still change, and a file can still be written, while it waits. -/
theorem waiting_command_changes_nothing : LeanCalcSpec.waiting_command_changes_nothing := sorry

/-- Typed or pasted cell text over 4,096 characters is refused, never cut short, by the step that would store it. A typed entry is refused with a message. When cells are pasted, one cell that is too long makes that step refuse the whole block. (See the promise on refused commands.) -/
theorem overlong_entry_is_refused_not_cut : LeanCalcSpec.overlong_entry_is_refused_not_cut := sorry

/-- Twelve editing steps either are refused, leave the workbook exactly as it was, or leave one that passes LeanCalc's full validity check. They place pasted cells (two forms), move cut cells, import CSV, sort, rename or delete a sheet, add or remove an object such as a chart, create or refresh a pivot table, and import functions. They are steps inside commands, so the formatting that Paste copies afterwards is not covered. -/
theorem checked_changes_leave_a_valid_workbook : LeanCalcSpec.checked_changes_leave_a_valid_workbook := sorry

/-- LeanCalc's save step records nothing if writing the file fails or no file name is chosen. A failed write stops it with the failure message. No file name, as when you cancel the Save window, ends it without changes. Answering No to one of the save's later warnings is not covered. (See the promise on refused commands.) -/
theorem failed_or_cancelled_save_is_not_recorded : LeanCalcSpec.failed_or_cancelled_save_is_not_recorded := sorry

/-- When the workbook and all its Undo and Redo versions are valid, most commands keep them all valid. Valid means passing LeanCalc's full validity check, which includes having 1 to 32 sheets with distinct names. This holds however the command's questions are answered. It does not cover New, Open, Import ODS, Close or starting the app, which replace the workbook, nor Add Sheet (including Shift-F11), Fill Down, Fill Right, Paste or Expand to 1,000 rows. -/
theorem checked_commands_keep_the_workbook_valid : LeanCalcSpec.checked_commands_keep_the_workbook_valid := sorry

end LeanCalcProofs
