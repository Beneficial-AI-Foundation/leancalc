import CODE.LeanCalc

/-!
# 5. Stability: bounds, budgets and reported errors

These are local bounds and error-handling guarantees, not a proof that the whole app never crashes. Native libraries, allocation failure and operating-system behavior remain outside the model.

These are user-facing promises, subject to the premises in each statement.
Their proofs live in PROOF; supporting specs are kept in SECONDARY_SPECS.
-/

-- Named premises make contracts readable even when their proof terms are unused.
set_option linter.unusedVariables false
namespace LeanCalcSpec

/--PRIMARY SPEC
Starting inside a sheet with complete 26-column rows, moving in any direction keeps the selected cell inside the sheet. -/
abbrev navigation_bounded : Prop :=
  ∀ (i size : Nat) (direction : String)
    (hi : i < size) (hrows : size % 26 = 0),
    moveCell i direction size < size

/--PRIMARY SPEC
Successful reference resolution returns a sheet and cell index inside the actual workbook storage. -/
abbrev resolved_indices_bounded : Prop :=
  ∀ (b : Phase2.Book) (context si i : Nat) (r : Phase2.Ref)
    (h : Phase2.resolve b context r = .ok (si,i)),
    si < b.size ∧ i < b[si]!.cells.size

/--PRIMARY SPEC
Writing at or beyond the sheet size leaves the sheet unchanged. -/
abbrev write_outside : Prop :=
  ∀ (s : Sheet) (i : Nat) (v : String) (h : s.size ≤ i),
    s.setIfInBounds i v = s

/--PRIMARY SPEC
An extracted region is no larger than either the source sheet or the requested interval. -/
abbrev extract_bounded : Prop :=
  ∀ (s : Sheet) (first last : Nat),
    (s.extract first last).size ≤ s.size ∧
    (s.extract first last).size ≤ last-first

/--PRIMARY SPEC
An empty or reversed extraction interval produces a zero-sized sheet. -/
abbrev extract_reversed : Prop :=
  ∀ (s : Sheet) (first last : Nat) (h : last ≤ first),
    (s.extract first last).size = 0

/--PRIMARY SPEC
The cell-input validator accepts exactly strings of at most 4096 characters with no NUL character. -/
abbrev valid_cell_contract : Prop :=
  ∀ (s : String),
    Phase2.validCell s = true ↔ s.length ≤ 4096 ∧ s.contains '\u0000' = false

/--PRIMARY SPEC
A work-budget tick at zero returns the visible limit error. -/
abbrev tick_zero : Prop :=
  tick.run 0 = .error "#LIMIT!"

/--PRIMARY SPEC
Cell evaluation at depth zero returns the limit error. -/
abbrev eval_depth_zero : Prop :=
  ∀ (b : Phase2.Book) (seen : List (Nat × Nat)) (si i budget : Nat),
    (Phase2.eval 0 b seen si i).run budget = .error "#LIMIT!"

/--PRIMARY SPEC
Expression evaluation at depth zero returns the limit error. -/
abbrev expr_depth_zero : Prop :=
  ∀ (b : Phase2.Book) (seen : List (Nat × Nat)) (si budget : Nat)
    (e : Phase2.Expr),
    (Phase2.evalExpr 0 b seen si e).run budget = .error "#LIMIT!"

/--PRIMARY SPEC
Expression evaluation with zero work budget returns the limit error, whatever its depth budget. -/
abbrev expr_budget_zero : Prop :=
  ∀ (fuel : Nat) (b : Phase2.Book) (seen : List (Nat × Nat))
    (si : Nat) (e : Phase2.Expr),
    (Phase2.evalExpr fuel b seen si e).run 0 = .error "#LIMIT!"

/--PRIMARY SPEC
Evaluation with an out-of-bounds sheet index returns a reference error before reading a cell. -/
abbrev eval_invalid_sheet : Prop :=
  ∀ (fuel budget si i : Nat) (b : Phase2.Book)
    (seen : List (Nat × Nat)) (h : b.size ≤ si),
    (Phase2.eval (fuel+1) b seen si i).run (budget+1) = .error "#REF!"

/--PRIMARY SPEC
Evaluation with an out-of-bounds cell index returns a reference error. -/
abbrev eval_invalid_cell : Prop :=
  ∀ (fuel budget si i : Nat) (b : Phase2.Book)
    (seen : List (Nat × Nat)) (h : b[si]!.cells.size ≤ i),
    (Phase2.eval (fuel+1) b seen si i).run (budget+1) = .error "#REF!"

/--PRIMARY SPEC
Revisiting an in-bounds cell already on the evaluation path returns a cycle error. -/
abbrev eval_cycle : Prop :=
  ∀ (fuel budget si i : Nat) (b : Phase2.Book)
    (seen : List (Nat × Nat)) (hs : si < b.size) (hi : i < b[si]!.cells.size)
    (h : (si,i) ∈ seen),
    (Phase2.eval (fuel+1) b seen si i).run (budget+1) = .error "#CYCLE!"

/--PRIMARY SPEC
Division whose denominator evaluates to zero returns the division-by-zero error. -/
abbrev division_by_zero : Prop :=
  ∀ (fuel n k l : Nat) (b : Phase2.Book)
    (seen : List (Nat × Nat)) (si : Nat) (a c : Phase2.Expr) (x : Rat)
    (ha : (Phase2.evalExpr fuel b seen si a).run n = .ok (.number x,k))
    (hc : (Phase2.evalExpr fuel b seen si c).run k = .ok (.number 0,l)),
    (Phase2.evalExpr (fuel+1) b seen si (.bin "/" a c)).run (n+1) = .error "#DIV/0!"

/--PRIMARY SPEC
MOD with a zero divisor returns the division-by-zero error. -/
abbrev mod_zero_error : Prop :=
  ∀ (x : Rat),
    MathFunctions.apply "MOD" [x,0] = .error "#DIV/0!"

/--PRIMARY SPEC
QUOTIENT with a zero divisor returns the division-by-zero error. -/
abbrev quotient_zero_error : Prop :=
  ∀ (x : Rat),
    MathFunctions.apply "QUOTIENT" [x,0] = .error "#DIV/0!"

/--PRIMARY SPEC
ABS with any argument count other than one returns a value error. -/
abbrev abs_wrong_arity : Prop :=
  ∀ (xs : List Rat) (h : xs.length ≠ 1),
    MathFunctions.apply "ABS" xs = .error "#VALUE!"

/--PRIMARY SPEC
MOD with any argument count other than two returns a value error. -/
abbrev mod_wrong_arity : Prop :=
  ∀ (xs : List Rat) (h : xs.length ≠ 2),
    MathFunctions.apply "MOD" xs = .error "#VALUE!"

/--PRIMARY SPEC
ROUND rejects a digit count whose truncated magnitude exceeds 100 with a numeric error. -/
abbrev round_digit_limit : Prop :=
  ∀ (x digits : Rat) (h : (MathFunctions.truncQ digits).natAbs > 100),
    MathFunctions.apply "ROUND" [x,digits] = .error "#NUM!"

/--PRIMARY SPEC
FACT rejects a numeric input below zero or above 170 with a numeric error. -/
abbrev factorial_domain : Prop :=
  ∀ (x : Rat) (h : x < 0 ∨ 170 < x),
    MathFunctions.apply "FACT" [x] = .error "#NUM!"

/--PRIMARY SPEC
LOG rejects a nonpositive argument, a nonpositive base, or base one with a numeric error. -/
abbrev logarithm_domain : Prop :=
  ∀ (x base : Rat) (h : x ≤ 0 ∨ base ≤ 0 ∨ base = 1),
    MathFunctions.apply "LOG" [x,base] = .error "#NUM!"

/--PRIMARY SPEC
Raising zero to a negative exponent returns the division-by-zero error. -/
abbrev power_zero_negative : Prop :=
  ∀ (y : Rat) (h : y < 0),
    MathFunctions.power 0 y = .error "#DIV/0!"

/--PRIMARY SPEC
VAR.S with fewer than two observations returns the division-by-zero error. -/
abbrev sample_variance_too_small : Prop :=
  ∀ (xs : List Rat) (h : xs.length ≤ 1),
    MathFunctions.apply "VAR.S" xs = .error "#DIV/0!"

end LeanCalcSpec
