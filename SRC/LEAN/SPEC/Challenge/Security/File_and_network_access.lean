import Challenge.Definitions.SPECS_FOR_HUMANS.Security.Effects

namespace LeanCalcProofs

/-- The step that returns a cell’s calculated value or error does nothing else: it does not access files or communicate outside the app. The same holds when returning the exact answer to arithmetic using only numbers, +, -, multiplication and division, with no division by zero and enough calculation allowance. -/
theorem calculation_results_no_effects : LeanCalcSpec.calculation_results_no_effects := sorry

/-- When already-read .lcalc file data cannot be understood, the step that handles it reports the error without accessing files or communicating outside the app. -/
theorem native_read_error_is_effect_free : LeanCalcSpec.native_read_error_is_effect_free := sorry

end LeanCalcProofs
