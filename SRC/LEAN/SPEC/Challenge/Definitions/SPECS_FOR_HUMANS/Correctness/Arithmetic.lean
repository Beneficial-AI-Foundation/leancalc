import CODE.Phase2

/-!
# Mathematical correctness

Exact rational arithmetic and conditional evaluation. These contracts start with parsed expressions or numeric arguments; they do not certify parsing, every spreadsheet function, or floating-point transcendental accuracy.

These are user-facing promises, subject to the premises in each statement.
Their proofs live in PROOFS; supporting specs are kept in SECONDARY_SPECS.
-/

-- Named premises make contracts readable even when their proof terms are unused.
set_option linter.unusedVariables false
namespace LeanCalcSpec

/-- Independent semantics for closed rational expressions. The last two indices
are the required evaluation depth and exact successful work cost. -/
inductive Exact : Phase2.Expr → Rat → Nat → Nat → Prop where
  | num (q : Rat) : Exact (.num q) q 1 1
  | neg {a x d c} : Exact a x d c → Exact (.neg a) (-x) (d+1) (c+1)
  | add {a b x y da db ca cb} : Exact a x da ca → Exact b y db cb →
      Exact (.bin "+" a b) (x+y) (max da db+1) (ca+cb+1)
  | sub {a b x y da db ca cb} : Exact a x da ca → Exact b y db cb →
      Exact (.bin "-" a b) (x-y) (max da db+1) (ca+cb+1)
  | mul {a b x y da db ca cb} : Exact a x da ca → Exact b y db cb →
      Exact (.bin "*" a b) (x*y) (max da db+1) (ca+cb+1)
  | div {a b x y da db ca cb} : Exact a x da ca → Exact b y db cb →
      y ≠ 0 → Exact (.bin "/" a b) (x/y) (max da db+1) (ca+cb+1)

/-- Mathematical sum, defined recursively rather than by the implementation fold. -/
def sumSpec : List Rat → Rat
  | [] => 0
  | q::qs => q + sumSpec qs

/-- Mathematical product; the empty product is one. -/
def productSpec : List Rat → Rat
  | [] => 1
  | q::qs => q * productSpec qs

/--PRIMARY SPEC
Once a formula has been read, LeanCalc gets the exact answer if the formula only adds,
subtracts, multiplies and divides numbers written into it, never divides by zero and stays
within the calculation limits. There is no rounding, and formulas that use other cells are
not covered. Each number and operation is one step of work. This is about the calculated
value, not the digits shown.
-/
def plain_arithmetic_is_exact : Prop :=
  ∀ {e q depth cost} (h : Exact e q depth cost)
    (b : Phase2.Book) (seen : List (Nat × Nat)) (si fuel budget : Nat)
    (hf : depth ≤ fuel) (hb : cost ≤ budget),
    (Phase2.evalExpr fuel b seen si e).run budget = .ok (.number q,budget-cost)

/--PRIMARY SPEC
Once the formula has been read, IF(test, if true, if false) calculates only the part the
test picks and gives exactly its result, as long as the test works out to a number. Zero
picks the “if false” part and any other number picks the “if true” part, so an error in
the part not picked does not matter.
-/
def if_calculates_only_chosen_part : Prop :=
  (∀ (fuel n k : Nat) (b : Phase2.Book)
      (seen : List (Nat × Nat)) (si : Nat) (condition yes no : Phase2.Expr)
      (h : (Phase2.evalExpr fuel b seen si condition).run n = .ok (.number 0,k)),
      (Phase2.evalExpr (fuel+1) b seen si (.call "IF" [condition,yes,no])).run (n+1) =
        (Phase2.evalExpr fuel b seen si no).run k) ∧
  (∀ (fuel n k : Nat) (b : Phase2.Book)
      (seen : List (Nat × Nat)) (si : Nat) (condition yes no : Phase2.Expr) (q : Rat)
      (hq : q ≠ 0)
      (h : (Phase2.evalExpr fuel b seen si condition).run n = .ok (.number q,k)),
      (Phase2.evalExpr (fuel+1) b seen si (.call "IF" [condition,yes,no])).run (n+1) =
        (Phase2.evalExpr fuel b seen si yes).run k)

/--PRIMARY SPEC
Once the formula has been read, IFERROR(value, fallback) gives the result of its first
part whenever that part works out without an error, and the fallback is then not used. If
the first part gives any error, even #LIMIT!, IFERROR gives whatever the fallback works
out to, and the work spent on the failed first part does not count toward the calculation
limits.
-/
def iferror_uses_fallback_only_on_error : Prop :=
  (∀ (fuel n k : Nat) (b : Phase2.Book)
      (seen : List (Nat × Nat)) (si : Nat) (a fallback : Phase2.Expr) (v : Phase2.Value)
      (h : (Phase2.evalExpr fuel b seen si a).run n = .ok (v,k)),
      (Phase2.evalExpr (fuel+1) b seen si (.call "IFERROR" [a,fallback])).run (n+1) = .ok (v,k)) ∧
  (∀ (fuel n : Nat) (b : Phase2.Book)
      (seen : List (Nat × Nat)) (si : Nat) (a fallback : Phase2.Expr) (error : String)
      (h : (Phase2.evalExpr fuel b seen si a).run n = .error error),
      (Phase2.evalExpr (fuel+1) b seen si (.call "IFERROR" [a,fallback])).run (n+1) =
        (Phase2.evalExpr fuel b seen si fallback).run n)

/--PRIMARY SPEC
Given a number, ABS removes its minus sign if it has one and leaves zero and positive
numbers unchanged. So the result is never negative, and a number and its negative give the
same result, such as 3 for both ABS(3) and ABS(-3).
-/
def absolute_value_properties : Prop :=
  (∀ (q : Rat),
      MathFunctions.apply "ABS" [q] =
      .ok (if q < 0 then -q else q)) ∧
  (∀ (q : Rat),
      0 ≤ MathFunctions.absQ q) ∧
  (∀ (q : Rat),
      MathFunctions.absQ (-q) = MathFunctions.absQ q)

/--PRIMARY SPEC
Given a number, SIGN gives -1 if it is negative, 0 if it is zero and 1 if it is positive.
-/
def sign_value : Prop :=
  ∀ (q : Rat),
    MathFunctions.apply "SIGN" [q] =
    .ok (if q < 0 then -1 else if q = 0 then 0 else 1)

/--PRIMARY SPEC
Given a number, NOT gives 1 if it is zero and 0 if it is any other number.
-/
def not_value : Prop :=
  ∀ (q : Rat),
    MathFunctions.apply "NOT" [q] =
    .ok (if q = 0 then 1 else 0)

/--PRIMARY SPEC
Given a number, INT rounds it down to the nearest whole number, so 2.7 becomes 2 and -2.7
becomes -3.
-/
def int_rounds_down : Prop :=
  ∀ (q : Rat),
    MathFunctions.apply "INT" [q] = .ok (Rat.ofInt q.floor)

/--PRIMARY SPEC
MOD(number, divisor) gives the remainder left after dividing the number by the divisor, as
long as the divisor is not zero. A remainder that is not zero has the same sign as the
divisor, so MOD(-7, 3) is 2 and MOD(7, -3) is -2.
-/
def mod_gives_remainder_with_divisor_sign : Prop :=
  ∀ (x y : Rat) (hy : y ≠ 0),
    MathFunctions.apply "MOD" [x,y] =
    .ok (x-y*Rat.ofInt (x/y).floor)

/--PRIMARY SPEC
QUOTIENT(number, divisor) divides the number by the divisor and drops any fraction,
keeping only the whole-number part, as long as the divisor is not zero. So QUOTIENT(7, 2)
is 3 and QUOTIENT(-7, 3) is -2.
-/
def quotient_drops_fraction : Prop :=
  ∀ (x y : Rat) (hy : y ≠ 0),
    MathFunctions.apply "QUOTIENT" [x,y] =
    .ok (Rat.ofInt (MathFunctions.truncQ (x/y)))

/--PRIMARY SPEC
SAVERAGE, LeanCalc's own averaging function, adds up the numbers it is given and divides
by how many there are, with no rounding. Given no numbers, it gives #DIV/0!. This covers
SAVERAGE only, not the usual AVERAGE function.
-/
def saverage_correct : Prop :=
  ∀ (xs : List Rat),
    MathFunctions.apply "SAVERAGE" xs =
    if xs = [] then .error "#DIV/0!"
    else .ok (sumSpec xs / Rat.ofInt (Int.ofNat xs.length))

/--PRIMARY SPEC
PRODUCT multiplies together all the numbers it is given, with no rounding. Given no
numbers, it gives 0.
-/
def product_correct : Prop :=
  ∀ (xs : List Rat),
    MathFunctions.apply "PRODUCT" xs =
    .ok (if xs = [] then 0 else productSpec xs)

/--PRIMARY SPEC
SUMSQ multiplies each number it is given by itself and adds up the results, with no
rounding. Given no numbers, it gives 0.
-/
def sumsq_correct : Prop :=
  ∀ (xs : List Rat),
    MathFunctions.apply "SUMSQ" xs =
    .ok (sumSpec (xs.map fun q => q*q))

/--PRIMARY SPEC
VAR.P gives the population variance of one or more numbers, a measure of how spread out
they are, with no rounding. It averages the numbers, subtracts that average from each one,
multiplies each difference by itself and averages the results.
-/
def population_variance_correct : Prop :=
  ∀ (xs : List Rat) (h : xs ≠ []),
    MathFunctions.apply "VAR.P" xs = .ok (
      let avg := sumSpec xs / Rat.ofInt (Int.ofNat xs.length)
      sumSpec (xs.map fun q => (q-avg)*(q-avg)) / Rat.ofInt (Int.ofNat xs.length))

/--PRIMARY SPEC
VAR.S gives the sample variance of two or more numbers, a measure of how spread out they
are, with no rounding. It averages the numbers, subtracts that average from each one,
multiplies each difference by itself, adds up the results and divides by one less than how
many numbers there are.
-/
def sample_variance_correct : Prop :=
  ∀ (xs : List Rat) (h : 2 ≤ xs.length),
    MathFunctions.apply "VAR.S" xs = .ok (
      let avg := sumSpec xs / Rat.ofInt (Int.ofNat xs.length)
      sumSpec (xs.map fun q => (q-avg)*(q-avg)) / Rat.ofInt (Int.ofNat (xs.length-1)))

/--PRIMARY SPEC
Given the same numbers, VAR always gives the same answer as VAR.S, or the same error.
-/
def var_equals_var_s : Prop :=
  ∀ (xs : List Rat),
    MathFunctions.apply "VAR" xs = MathFunctions.apply "VAR.S" xs

end LeanCalcSpec
