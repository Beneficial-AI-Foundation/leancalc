import Challenge.Definitions.SPECS_FOR_HUMANS.Correctness.Arithmetic

namespace LeanCalcProofs

/-- Once a formula has been read, LeanCalc gets the exact answer if the formula only adds, subtracts, multiplies and divides numbers written into it, never divides by zero and stays within the calculation limits. There is no rounding, and formulas that use other cells are not covered. Each number and operation is one step of work. This is about the calculated value, not the digits shown. -/
theorem plain_arithmetic_is_exact : LeanCalcSpec.plain_arithmetic_is_exact := sorry

/-- Once the formula has been read, IF(test, if true, if false) calculates only the part the test picks and gives exactly its result, as long as the test works out to a number. Zero picks the “if false” part and any other number picks the “if true” part, so an error in the part not picked does not matter. -/
theorem if_calculates_only_chosen_part : LeanCalcSpec.if_calculates_only_chosen_part := sorry

/-- Once the formula has been read, IFERROR(value, fallback) gives the result of its first part whenever that part works out without an error, and the fallback is then not used. If the first part gives any error, even #LIMIT!, IFERROR gives whatever the fallback works out to, and the work spent on the failed first part does not count toward the calculation limits. -/
theorem iferror_uses_fallback_only_on_error : LeanCalcSpec.iferror_uses_fallback_only_on_error := sorry

/-- Given a number, ABS removes its minus sign if it has one and leaves zero and positive numbers unchanged. So the result is never negative, and a number and its negative give the same result, such as 3 for both ABS(3) and ABS(-3). -/
theorem absolute_value_properties : LeanCalcSpec.absolute_value_properties := sorry

/-- Given a number, SIGN gives -1 if it is negative, 0 if it is zero and 1 if it is positive. -/
theorem sign_value : LeanCalcSpec.sign_value := sorry

/-- Given a number, NOT gives 1 if it is zero and 0 if it is any other number. -/
theorem not_value : LeanCalcSpec.not_value := sorry

/-- Given a number, INT rounds it down to the nearest whole number, so 2.7 becomes 2 and -2.7 becomes -3. -/
theorem int_rounds_down : LeanCalcSpec.int_rounds_down := sorry

/-- MOD(number, divisor) gives the remainder left after dividing the number by the divisor, as long as the divisor is not zero. A remainder that is not zero has the same sign as the divisor, so MOD(-7, 3) is 2 and MOD(7, -3) is -2. -/
theorem mod_gives_remainder_with_divisor_sign : LeanCalcSpec.mod_gives_remainder_with_divisor_sign := sorry

/-- QUOTIENT(number, divisor) divides the number by the divisor and drops any fraction, keeping only the whole-number part, as long as the divisor is not zero. So QUOTIENT(7, 2) is 3 and QUOTIENT(-7, 3) is -2. -/
theorem quotient_drops_fraction : LeanCalcSpec.quotient_drops_fraction := sorry

/-- SAVERAGE, LeanCalc's own averaging function, adds up the numbers it is given and divides by how many there are, with no rounding. Given no numbers, it gives #DIV/0!. This covers SAVERAGE only, not the usual AVERAGE function. -/
theorem saverage_correct : LeanCalcSpec.saverage_correct := sorry

/-- PRODUCT multiplies together all the numbers it is given, with no rounding. Given no numbers, it gives 0. -/
theorem product_correct : LeanCalcSpec.product_correct := sorry

/-- SUMSQ multiplies each number it is given by itself and adds up the results, with no rounding. Given no numbers, it gives 0. -/
theorem sumsq_correct : LeanCalcSpec.sumsq_correct := sorry

/-- VAR.P gives the population variance of one or more numbers, a measure of how spread out they are, with no rounding. It averages the numbers, subtracts that average from each one, multiplies each difference by itself and averages the results. -/
theorem population_variance_correct : LeanCalcSpec.population_variance_correct := sorry

/-- VAR.S gives the sample variance of two or more numbers, a measure of how spread out they are, with no rounding. It averages the numbers, subtracts that average from each one, multiplies each difference by itself, adds up the results and divides by one less than how many numbers there are. -/
theorem sample_variance_correct : LeanCalcSpec.sample_variance_correct := sorry

/-- Given the same numbers, VAR always gives the same answer as VAR.S, or the same error. -/
theorem var_equals_var_s : LeanCalcSpec.var_equals_var_s := sorry

end LeanCalcProofs
