import Challenge.Definitions.SPECS_FOR_HUMANS.Correctness.Arithmetic

namespace LeanCalcProofs

/-- Once a formula has been read as arithmetic using only numbers, +, -, multiplication and division, its calculation gives the exact answer without rounding, counting one step per number or operation. Division must be by a nonzero number, and the calculation limits must allow it to finish. -/
theorem plain_arithmetic_is_exact : LeanCalcSpec.plain_arithmetic_is_exact := sorry

/-- For IF with all three parts, when the test works out to a number, zero picks the “if false” part and any other number picks the “if true” part. Only the chosen part is calculated, so an error in the other part does not matter. -/
theorem if_calculates_only_chosen_part : LeanCalcSpec.if_calculates_only_chosen_part := sorry

/-- IFERROR gives its first entry's result when that calculates without an error. Otherwise it gives whatever its second entry calculates to, and the work spent on the failed first attempt is not counted against the second. -/
theorem iferror_uses_fallback_only_on_error : LeanCalcSpec.iferror_uses_fallback_only_on_error := sorry

/-- ABS removes a number's minus sign, if present, and leaves zero and positive numbers unchanged. The result is never negative, and a number and its negative give the same result: 3 and -3 both give 3. -/
theorem absolute_value_properties : LeanCalcSpec.absolute_value_properties := sorry

/-- SIGN returns -1 for a negative number, 0 for zero, and 1 for a positive number. -/
theorem sign_value : LeanCalcSpec.sign_value := sorry

/-- For numeric inputs, NOT returns 1 for zero and 0 for every other number. -/
theorem not_value : LeanCalcSpec.not_value := sorry

/-- INT rounds down to the nearest whole number: for example, 2.7 becomes 2 and -2.7 becomes -3. -/
theorem int_rounds_down : LeanCalcSpec.int_rounds_down := sorry

/-- For a nonzero second number, MOD gives the remainder after division, with the same sign as that second number unless the remainder is zero. For example, MOD(-7, 3) is 2. -/
theorem mod_gives_remainder_with_divisor_sign : LeanCalcSpec.mod_gives_remainder_with_divisor_sign := sorry

/-- For a nonzero second number, QUOTIENT divides the two numbers and drops the fractional part: for example, -7 divided by 3 gives -2. -/
theorem quotient_drops_fraction : LeanCalcSpec.quotient_drops_fraction := sorry

/-- SAVERAGE, LeanCalc's averaging function for a list of numbers, adds them and divides by how many there are, without rounding. With no numbers it reports #DIV/0! (division by zero). This is about SAVERAGE itself, not the ordinary AVERAGE function. -/
theorem saverage_correct : LeanCalcSpec.saverage_correct := sorry

/-- PRODUCT multiplies all supplied numbers together. With no numbers, it returns 0. -/
theorem product_correct : LeanCalcSpec.product_correct := sorry

/-- SUMSQ multiplies each supplied number by itself, then adds the results without rounding. -/
theorem sumsq_correct : LeanCalcSpec.sumsq_correct := sorry

/-- With at least one number, VAR.P measures spread by averaging the numbers, subtracting that average from each number, multiplying each difference by itself, and averaging those results. All calculations are exact, without rounding. -/
theorem population_variance_correct : LeanCalcSpec.population_variance_correct := sorry

/-- With at least two numbers, VAR.S averages them, subtracts that average from each number, multiplies each difference by itself, adds those results, and divides by one less than the number of inputs. All calculations are exact, without rounding. -/
theorem sample_variance_correct : LeanCalcSpec.sample_variance_correct := sorry

/-- For any list of numbers, VAR gives exactly the same answer or error as VAR.S. -/
theorem var_equals_var_s : LeanCalcSpec.var_equals_var_s := sorry

end LeanCalcProofs
