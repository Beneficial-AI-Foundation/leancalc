import Challenge.Definitions.SPECS_FOR_HUMANS.Privacy.Calculation

namespace LeanCalcProofs

/-- For arithmetic using only numbers, +, -, multiplication and division, with no division by zero, changing the workbook, active sheet or previously followed cell references cannot change the result or steps used, provided the calculation limits allow it to finish. -/
theorem exact_workbook_noninterference : LeanCalcSpec.exact_workbook_noninterference := sorry

end LeanCalcProofs
