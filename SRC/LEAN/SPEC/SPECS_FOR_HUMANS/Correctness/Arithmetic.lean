import CODE.Phase2

/-!
# Mathematical correctness

Exact rational arithmetic and conditional evaluation. These contracts start with parsed expressions or numeric arguments; they do not certify parsing, every spreadsheet function, or floating-point transcendental accuracy.

These are user-facing promises, subject to the premises in each statement.
Their proofs live in PROOF; supporting specs are kept in SECONDARY_SPECS.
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
Once a formula has been read as arithmetic using only numbers, +, -, multiplication and
division, its calculation gives the exact answer without rounding, counting one step per
number or operation. Division must be by a nonzero number, and the calculation limits must
allow it to finish. -/
abbrev exact_evaluation : Prop :=
  ∀ {e q depth cost} (h : Exact e q depth cost)
    (b : Phase2.Book) (seen : List (Nat × Nat)) (si fuel budget : Nat)
    (hf : depth ≤ fuel) (hb : cost ≤ budget),
    (Phase2.evalExpr fuel b seen si e).run budget = .ok (.number q,budget-cost)

/--PRIMARY SPEC
When IF’s test successfully gives a number, zero selects the “if false” choice and any
other number selects “if true”. Only the selected choice is calculated, using the
allowance left after the test. Errors in the unused choice do not affect the result. -/
abbrev if_selected_branch : Prop :=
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
IFERROR returns a successful first result without calculating the alternative or using
more steps. If the first calculation fails, it tries the alternative with the step
allowance available before that attempt, after charging one step for IFERROR itself. -/
abbrev iferror_alternative : Prop :=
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
If calculation limits allow the initial check, a formula already marked with an error
returns that same error. -/
abbrev eval_error : Prop :=
  ∀ (fuel budget : Nat) (b : Phase2.Book) (seen : List (Nat × Nat))
    (si : Nat) (error : String),
    (Phase2.evalExpr (fuel+1) b seen si (.err error)).run (budget+1) =
      .error error

/--PRIMARY SPEC
ABS removes a number’s minus sign, if present, and leaves zero and positive numbers
unchanged. Its underlying calculation is never negative and gives the same result for a
number and its negative: for example, 3 and -3 both give 3. -/
abbrev absolute_value_properties : Prop :=
  (∀ (q : Rat),
      MathFunctions.apply "ABS" [q] =
      .ok (if q < 0 then -q else q)) ∧
  (∀ (q : Rat),
      0 ≤ MathFunctions.absQ q) ∧
  (∀ (q : Rat),
      MathFunctions.absQ (-q) = MathFunctions.absQ q)

/--PRIMARY SPEC
SIGN returns -1 for a negative number, 0 for zero, and 1 for a positive number. -/
abbrev sign_value : Prop :=
  ∀ (q : Rat),
    MathFunctions.apply "SIGN" [q] =
    .ok (if q < 0 then -1 else if q = 0 then 0 else 1)

/--PRIMARY SPEC
For numeric inputs, NOT returns 1 for zero and 0 for every other number. -/
abbrev not_value : Prop :=
  ∀ (q : Rat),
    MathFunctions.apply "NOT" [q] =
    .ok (if q = 0 then 1 else 0)

/--PRIMARY SPEC
INT rounds down to the nearest whole number: for example, 2.7 becomes 2 and -2.7 becomes
-3. -/
abbrev int_floor : Prop :=
  ∀ (q : Rat),
    MathFunctions.apply "INT" [q] = .ok (Rat.ofInt q.floor)

/--PRIMARY SPEC
For a nonzero second number, MOD gives the remainder after division, with the same sign as
that second number unless the remainder is zero. For example, MOD(-7, 3) is 2. -/
abbrev mod_value : Prop :=
  ∀ (x y : Rat) (hy : y ≠ 0),
    MathFunctions.apply "MOD" [x,y] =
    .ok (x-y*Rat.ofInt (x/y).floor)

/--PRIMARY SPEC
For a nonzero second number, QUOTIENT divides the two numbers and drops the fractional
part: for example, -7 divided by 3 gives -2. -/
abbrev quotient_value : Prop :=
  ∀ (x y : Rat) (hy : y ≠ 0),
    MathFunctions.apply "QUOTIENT" [x,y] =
    .ok (Rat.ofInt (MathFunctions.truncQ (x/y)))

/--PRIMARY SPEC
SAVERAGE adds the supplied numbers and divides by how many there are, without rounding.
With no numbers, it reports #DIV/0! (division by zero). -/
abbrev saverage_correct : Prop :=
  ∀ (xs : List Rat),
    MathFunctions.apply "SAVERAGE" xs =
    if xs = [] then .error "#DIV/0!"
    else .ok (sumSpec xs / Rat.ofInt (Int.ofNat xs.length))

/--PRIMARY SPEC
PRODUCT multiplies all supplied numbers together. With no numbers, it returns 0. -/
abbrev product_correct : Prop :=
  ∀ (xs : List Rat),
    MathFunctions.apply "PRODUCT" xs =
    .ok (if xs = [] then 0 else productSpec xs)

/--PRIMARY SPEC
SUMSQ multiplies each supplied number by itself, then adds the results without rounding. -/
abbrev sumsq_correct : Prop :=
  ∀ (xs : List Rat),
    MathFunctions.apply "SUMSQ" xs =
    .ok (sumSpec (xs.map fun q => q*q))

/--PRIMARY SPEC
With at least one number, VAR.P measures spread by averaging the numbers, subtracting that
average from each number, multiplying each difference by itself, and averaging those
results. All calculations are exact, without rounding. -/
abbrev population_variance_correct : Prop :=
  ∀ (xs : List Rat) (h : xs ≠ []),
    MathFunctions.apply "VAR.P" xs = .ok (
      let avg := sumSpec xs / Rat.ofInt (Int.ofNat xs.length)
      sumSpec (xs.map fun q => (q-avg)*(q-avg)) / Rat.ofInt (Int.ofNat xs.length))

/--PRIMARY SPEC
With at least two numbers, VAR.S averages them, subtracts that average from each number,
multiplies each difference by itself, adds those results, and divides by one less than the
number of inputs. All calculations are exact, without rounding. -/
abbrev sample_variance_correct : Prop :=
  ∀ (xs : List Rat) (h : 2 ≤ xs.length),
    MathFunctions.apply "VAR.S" xs = .ok (
      let avg := sumSpec xs / Rat.ofInt (Int.ofNat xs.length)
      sumSpec (xs.map fun q => (q-avg)*(q-avg)) / Rat.ofInt (Int.ofNat (xs.length-1)))

/--PRIMARY SPEC
For any list of numbers, VAR gives exactly the same answer or error as VAR.S. -/
abbrev variance_alias : Prop :=
  ∀ (xs : List Rat),
    MathFunctions.apply "VAR" xs = MathFunctions.apply "VAR.S" xs

end LeanCalcSpec
