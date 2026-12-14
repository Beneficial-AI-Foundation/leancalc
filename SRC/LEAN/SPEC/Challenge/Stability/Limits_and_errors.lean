import Challenge.Definitions.SPECS_FOR_HUMANS.Stability.Bounds

namespace LeanCalcProofs

/-- On a sheet made of complete 26-column rows, moving from a cell inside the sheet always leaves the selection inside the sheet. -/
theorem navigation_bounded : LeanCalcSpec.navigation_bounded := sorry

/-- Whenever a cell reference is successfully located, both its sheet and its cell exist in the workbook. -/
theorem resolved_indices_bounded : LeanCalcSpec.resolved_indices_bounded := sorry

/-- An attempt to change a cell beyond the sheet’s last cell leaves the sheet unchanged. -/
theorem write_outside : LeanCalcSpec.write_outside := sorry

/-- Taking a section of a sheet produces no more cells than either the original sheet or the requested section allows. If the section’s end is at or before its start, the result has no cells. -/
theorem extraction_bounds : LeanCalcSpec.extraction_bounds := sorry

/-- The cell-text check accepts text exactly when it has at most 4,096 characters and contains no null character (an invisible character used by some software to mark the end of text). -/
theorem valid_cell_contract : LeanCalcSpec.valid_cell_contract := sorry

/-- After a change to the workbook, Undo stores at most 100 earlier workbook states. -/
theorem changed_edit_history_bound : LeanCalcSpec.changed_edit_history_bound := sorry

/-- Calculating a cell or formula reports #LIMIT! when no further levels of calculation are allowed. Calculating a formula, or requesting another calculation step, also reports #LIMIT! when no steps remain. #LIMIT! means a calculation limit has been reached. -/
theorem calculation_limits : LeanCalcSpec.calculation_limits := sorry

/-- If calculation limits allow the initial check, trying to calculate a cell on a nonexistent sheet or beyond a sheet’s last cell reports #REF! (invalid cell reference), before reading that cell. -/
theorem invalid_references : LeanCalcSpec.invalid_references := sorry

/-- If calculation limits allow the check, returning to an existing cell already being calculated reports #CYCLE!: the calculation depends on itself, directly or through other cells. -/
theorem eval_cycle : LeanCalcSpec.eval_cycle := sorry

/-- Dividing by zero reports #DIV/0! when both sides have successfully calculated as numbers. MOD and QUOTIENT also report #DIV/0! for a zero second number, as does raising zero to a negative power, such as 0^-1. #DIV/0! means division by zero. -/
theorem division_zero_errors : LeanCalcSpec.division_zero_errors := sorry

/-- ABS requires one number and MOD requires two. Supplying any other number of numeric inputs reports #VALUE! (invalid input). -/
theorem function_input_counts : LeanCalcSpec.function_input_counts := sorry

/-- ROUND reports #NUM! (invalid number) if its rounding-position setting is outside -100 to 100 after dropping any fractional part. For example, 100.9 is treated as 100. -/
theorem round_digit_limit : LeanCalcSpec.round_digit_limit := sorry

/-- FACT, which multiplies the whole numbers from 1 up to a chosen number, reports #NUM! (invalid number) for an input below 0 or above 170. -/
theorem factorial_domain : LeanCalcSpec.factorial_domain := sorry

/-- LOG asks what power of one number produces another. It reports #NUM! (invalid number) if either number is zero or negative, or if the number being raised to a power is 1. -/
theorem logarithm_domain : LeanCalcSpec.logarithm_domain := sorry

/-- VAR.S, which measures how spread out a sample’s numbers are, reports #DIV/0! if given fewer than two numbers. -/
theorem sample_variance_too_small : LeanCalcSpec.sample_variance_too_small := sorry

end LeanCalcProofs
