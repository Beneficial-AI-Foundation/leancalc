import Challenge.Definitions.SPECS_FOR_HUMANS.Privacy_and_Security.Calculations

namespace LeanCalcProofs

/-- Once a formula has been read as arithmetic using only numbers, +, -, multiplication and division, with no division by zero, its result does not depend on anything else in the workbook: changing other cells or sheets cannot change it. The calculation limits must allow it to finish. -/
theorem plain_arithmetic_ignores_rest_of_workbook : LeanCalcSpec.plain_arithmetic_ignores_rest_of_workbook := sorry

end LeanCalcProofs
