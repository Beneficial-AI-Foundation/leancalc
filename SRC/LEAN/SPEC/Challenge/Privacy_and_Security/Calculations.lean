import Challenge.Definitions.SPECS_FOR_HUMANS.Privacy_and_Security.Calculations

namespace LeanCalcProofs

/-- Once LeanCalc has read it, a formula of numbers using only +, -, multiplication and division, with no division by zero, gives the same result whatever else is in your workbook, within the calculation limits. Changing other cells or sheets cannot change it. The promise covers the calculation, not how LeanCalc reads what you typed. -/
theorem plain_arithmetic_ignores_rest_of_workbook : LeanCalcSpec.plain_arithmetic_ignores_rest_of_workbook := sorry

end LeanCalcProofs
