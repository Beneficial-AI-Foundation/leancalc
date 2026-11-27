import CODE.Phase2

/-!
# 1. Mathematical correctness

Exact rational arithmetic and conditional evaluation. These contracts start with parsed expressions or numeric arguments; they do not certify parsing, every spreadsheet function, or floating-point transcendental accuracy.

Each named Prop below is a specification; its matching theorem lives in PROOF.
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

/-- A numeric literal evaluates to its exact rational value and uses one unit of work. -/
abbrev eval_number : Prop :=
  ∀ (fuel budget : Nat) (b : Phase2.Book) (seen : List (Nat × Nat))
    (si : Nat) (q : Rat),
    (Phase2.evalExpr (fuel+1) b seen si (.num q)).run (budget+1) =
      .ok (.number q, budget)

/-- An explicit error expression returns that same error. -/
abbrev eval_error : Prop :=
  ∀ (fuel budget : Nat) (b : Phase2.Book) (seen : List (Nat × Nat))
    (si : Nat) (error : String),
    (Phase2.evalExpr (fuel+1) b seen si (.err error)).run (budget+1) =
      .error error

/-- Every expression described by Exact evaluates to the specified rational result, with precisely the specified work cost, when depth and work budgets suffice. -/
abbrev exact_evaluation : Prop :=
  ∀ {e q depth cost} (h : Exact e q depth cost)
    (b : Phase2.Book) (seen : List (Nat × Nat)) (si fuel budget : Nat)
    (hf : depth ≤ fuel) (hb : cost ≤ budget),
    (Phase2.evalExpr fuel b seen si e).run budget = .ok (.number q,budget-cost)

/-- ABS returns the input unchanged when nonnegative and negates a negative input. -/
abbrev absolute_value : Prop :=
  ∀ (q : Rat),
    MathFunctions.apply "ABS" [q] =
    .ok (if q < 0 then -q else q)

/-- The ABS helper agrees with the rational library's mathematical absolute value. -/
abbrev abs_matches_rational_abs : Prop :=
  ∀ (q : Rat),
    MathFunctions.absQ q = q.abs

/-- The ABS helper never returns a negative rational number. -/
abbrev abs_nonnegative : Prop :=
  ∀ (q : Rat),
    0 ≤ MathFunctions.absQ q

/-- Changing the sign of an input does not change its absolute value. -/
abbrev abs_negation_invariant : Prop :=
  ∀ (q : Rat),
    MathFunctions.absQ (-q) = MathFunctions.absQ q

/-- SIGN returns minus one, zero, or one according to the sign of its input. -/
abbrev sign_value : Prop :=
  ∀ (q : Rat),
    MathFunctions.apply "SIGN" [q] =
    .ok (if q < 0 then -1 else if q = 0 then 0 else 1)

/-- NOT returns one for zero and zero for every nonzero numeric input. -/
abbrev not_value : Prop :=
  ∀ (q : Rat),
    MathFunctions.apply "NOT" [q] =
    .ok (if q = 0 then 1 else 0)

/-- INT rounds a rational down to its mathematical floor, including negative values. -/
abbrev int_floor : Prop :=
  ∀ (q : Rat),
    MathFunctions.apply "INT" [q] = .ok (Rat.ofInt q.floor)

/-- For a nonzero divisor, MOD returns x minus y times floor(x/y). -/
abbrev mod_value : Prop :=
  ∀ (x y : Rat) (hy : y ≠ 0),
    MathFunctions.apply "MOD" [x,y] =
    .ok (x-y*Rat.ofInt (x/y).floor)

/-- For a nonzero divisor, QUOTIENT returns the ratio truncated toward zero. -/
abbrev quotient_value : Prop :=
  ∀ (x y : Rat) (hy : y ≠ 0),
    MathFunctions.apply "QUOTIENT" [x,y] =
    .ok (Rat.ofInt (MathFunctions.truncQ (x/y)))

/-- SAVERAGE returns the exact sum divided by the number of arguments; an empty list returns a division error. -/
abbrev saverage_correct : Prop :=
  ∀ (xs : List Rat),
    MathFunctions.apply "SAVERAGE" xs =
    if xs = [] then .error "#DIV/0!"
    else .ok (sumSpec xs / Rat.ofInt (Int.ofNat xs.length))

/-- PRODUCT returns the mathematical product for a nonempty list and the spreadsheet convention zero for an empty list. -/
abbrev product_correct : Prop :=
  ∀ (xs : List Rat),
    MathFunctions.apply "PRODUCT" xs =
    .ok (if xs = [] then 0 else productSpec xs)

/-- SUMSQ returns the exact sum of the squares of all arguments. -/
abbrev sumsq_correct : Prop :=
  ∀ (xs : List Rat),
    MathFunctions.apply "SUMSQ" xs =
    .ok (sumSpec (xs.map fun q => q*q))

/-- For a nonempty population, VAR.P is the exact mean squared deviation from the exact mean. -/
abbrev population_variance_correct : Prop :=
  ∀ (xs : List Rat) (h : xs ≠ []),
    MathFunctions.apply "VAR.P" xs = .ok (
      let avg := sumSpec xs / Rat.ofInt (Int.ofNat xs.length)
      sumSpec (xs.map fun q => (q-avg)*(q-avg)) / Rat.ofInt (Int.ofNat xs.length))

/-- For at least two observations, VAR.S divides the exact sum of squared deviations by n minus one. -/
abbrev sample_variance_correct : Prop :=
  ∀ (xs : List Rat) (h : 2 ≤ xs.length),
    MathFunctions.apply "VAR.S" xs = .ok (
      let avg := sumSpec xs / Rat.ofInt (Int.ofNat xs.length)
      sumSpec (xs.map fun q => (q-avg)*(q-avg)) / Rat.ofInt (Int.ofNat (xs.length-1)))

/-- VAR produces exactly the same result as VAR.S for every list of numeric arguments. -/
abbrev variance_alias : Prop :=
  ∀ (xs : List Rat),
    MathFunctions.apply "VAR" xs = MathFunctions.apply "VAR.S" xs

/-- When IF's condition evaluates to zero, only the false branch is evaluated; the other branch can even contain an error. -/
abbrev if_zero_lazy : Prop :=
  ∀ (fuel n k : Nat) (b : Phase2.Book)
    (seen : List (Nat × Nat)) (si : Nat) (condition yes no : Phase2.Expr)
    (h : (Phase2.evalExpr fuel b seen si condition).run n = .ok (.number 0,k)),
    (Phase2.evalExpr (fuel+1) b seen si (.call "IF" [condition,yes,no])).run (n+1) =
      (Phase2.evalExpr fuel b seen si no).run k

/-- When IF's condition evaluates to a nonzero number, only the true branch is evaluated. -/
abbrev if_nonzero_lazy : Prop :=
  ∀ (fuel n k : Nat) (b : Phase2.Book)
    (seen : List (Nat × Nat)) (si : Nat) (condition yes no : Phase2.Expr) (q : Rat)
    (hq : q ≠ 0)
    (h : (Phase2.evalExpr fuel b seen si condition).run n = .ok (.number q,k)),
    (Phase2.evalExpr (fuel+1) b seen si (.call "IF" [condition,yes,no])).run (n+1) =
      (Phase2.evalExpr fuel b seen si yes).run k

/-- IFERROR preserves a successful first result and its remaining work budget without evaluating the fallback. -/
abbrev iferror_success : Prop :=
  ∀ (fuel n k : Nat) (b : Phase2.Book)
    (seen : List (Nat × Nat)) (si : Nat) (a fallback : Phase2.Expr) (v : Phase2.Value)
    (h : (Phase2.evalExpr fuel b seen si a).run n = .ok (v,k)),
    (Phase2.evalExpr (fuel+1) b seen si (.call "IFERROR" [a,fallback])).run (n+1) = .ok (v,k)

/-- When the first expression fails, IFERROR evaluates its fallback using the original post-tick budget. -/
abbrev iferror_failure : Prop :=
  ∀ (fuel n : Nat) (b : Phase2.Book)
    (seen : List (Nat × Nat)) (si : Nat) (a fallback : Phase2.Expr) (error : String)
    (h : (Phase2.evalExpr fuel b seen si a).run n = .error error),
    (Phase2.evalExpr (fuel+1) b seen si (.call "IFERROR" [a,fallback])).run (n+1) =
      (Phase2.evalExpr fuel b seen si fallback).run n

end LeanCalcSpec
