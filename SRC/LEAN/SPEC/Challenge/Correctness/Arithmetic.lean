import Challenge.Definitions.SPECS_FOR_HUMANS.Correctness.Arithmetic

namespace LeanCalcProofs

/-- Once a formula has been read as arithmetic using only numbers, +, -, multiplication and division, its calculation gives the exact answer without rounding, counting one step per number or operation. Division must be by a nonzero number, and the calculation limits must allow it to finish. -/
theorem exact_evaluation : LeanCalcSpec.exact_evaluation := sorry

/-- When IF’s test successfully gives a number, zero selects the “if false” choice and any other number selects “if true”. Only the selected choice is calculated, using the allowance left after the test. Errors in the unused choice do not affect the result. -/
theorem if_selected_branch : LeanCalcSpec.if_selected_branch := sorry

/-- IFERROR returns a successful first result without calculating the alternative or using more steps. If the first calculation fails, it tries the alternative with the step allowance available before that attempt, after charging one step for IFERROR itself. -/
theorem iferror_alternative : LeanCalcSpec.iferror_alternative := sorry

/-- If calculation limits allow the initial check, a formula already marked with an error returns that same error. -/
theorem eval_error : LeanCalcSpec.eval_error := sorry

/-- ABS removes a number’s minus sign, if present, and leaves zero and positive numbers unchanged. Its underlying calculation is never negative and gives the same result for a number and its negative: for example, 3 and -3 both give 3. -/
theorem absolute_value_properties : LeanCalcSpec.absolute_value_properties := sorry

/-- SIGN returns -1 for a negative number, 0 for zero, and 1 for a positive number. -/
theorem sign_value : LeanCalcSpec.sign_value := sorry

/-- For numeric inputs, NOT returns 1 for zero and 0 for every other number. -/
theorem not_value : LeanCalcSpec.not_value := sorry

/-- INT rounds down to the nearest whole number: for example, 2.7 becomes 2 and -2.7 becomes -3. -/
theorem int_floor : LeanCalcSpec.int_floor := sorry

/-- For a nonzero second number, MOD gives the remainder after division, with the same sign as that second number unless the remainder is zero. For example, MOD(-7, 3) is 2. -/
theorem mod_value : LeanCalcSpec.mod_value := sorry

/-- For a nonzero second number, QUOTIENT divides the two numbers and drops the fractional part: for example, -7 divided by 3 gives -2. -/
theorem quotient_value : LeanCalcSpec.quotient_value := sorry

/-- SAVERAGE adds the supplied numbers and divides by how many there are, without rounding. With no numbers, it reports #DIV/0! (division by zero). -/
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
theorem variance_alias : LeanCalcSpec.variance_alias := sorry

end LeanCalcProofs
