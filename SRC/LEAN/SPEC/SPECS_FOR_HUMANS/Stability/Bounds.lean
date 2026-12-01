import CODE.LeanCalc

/-!
# Stability: bounds, budgets and reported errors

These are local bounds and error-handling guarantees, not a proof that the whole app never crashes. Native libraries, allocation failure and operating-system behavior remain outside the model.

These are user-facing promises, subject to the premises in each statement.
Their proofs live in PROOF; supporting specs are kept in SECONDARY_SPECS.
-/

-- Named premises make contracts readable even when their proof terms are unused.
set_option linter.unusedVariables false
namespace LeanCalcSpec

/--PRIMARY SPEC
On a sheet made of complete 26-column rows, moving from a cell inside the sheet always
leaves the selection inside the sheet. -/
abbrev navigation_bounded : Prop :=
  ∀ (i size : Nat) (direction : String)
    (hi : i < size) (hrows : size % 26 = 0),
    moveCell i direction size < size

/--PRIMARY SPEC
Whenever a cell reference is successfully located, both its sheet and its cell exist in
the workbook. -/
abbrev resolved_indices_bounded : Prop :=
  ∀ (b : Phase2.Book) (context si i : Nat) (r : Phase2.Ref)
    (h : Phase2.resolve b context r = .ok (si,i)),
    si < b.size ∧ i < b[si]!.cells.size

/--PRIMARY SPEC
An attempt to change a cell beyond the sheet’s last cell leaves the sheet unchanged. -/
abbrev write_outside : Prop :=
  ∀ (s : Sheet) (i : Nat) (v : String) (h : s.size ≤ i),
    s.setIfInBounds i v = s

/--PRIMARY SPEC
Taking a section of a sheet produces no more cells than either the original sheet or the
requested section allows. If the section’s end is at or before its start, the result has
no cells. -/
abbrev extraction_bounds : Prop :=
  (∀ (s : Sheet) (first last : Nat),
      (s.extract first last).size ≤ s.size ∧
      (s.extract first last).size ≤ last-first) ∧
  (∀ (s : Sheet) (first last : Nat) (h : last ≤ first),
      (s.extract first last).size = 0)

/--PRIMARY SPEC
The cell-text check accepts text exactly when it has at most 4,096 characters and contains
no null character (an invisible character used by some software to mark the end of text). -/
abbrev valid_cell_contract : Prop :=
  ∀ (s : String),
    Phase2.validCell s = true ↔ s.length ≤ 4096 ∧ s.contains '\u0000' = false

/--PRIMARY SPEC
After a change to the workbook, Undo stores at most 100 earlier workbook states. -/
abbrev changed_edit_history_bound : Prop :=
  ∀ (m : Phase2.Model) (b : Phase2.Book) (active : Nat)
    (h : (b == m.book) = false),
    (Phase2.updateBook m b active).undo.length ≤ 100

/--PRIMARY SPEC
Calculating a cell or formula reports #LIMIT! when no further levels of calculation are
allowed. Calculating a formula, or requesting another calculation step, also reports
#LIMIT! when no steps remain. #LIMIT! means a calculation limit has been reached. -/
abbrev calculation_limits : Prop :=
  (∀ (b : Phase2.Book) (seen : List (Nat × Nat)) (si i budget : Nat),
      (Phase2.eval 0 b seen si i).run budget = .error "#LIMIT!") ∧
  (∀ (b : Phase2.Book) (seen : List (Nat × Nat)) (si budget : Nat)
      (e : Phase2.Expr),
      (Phase2.evalExpr 0 b seen si e).run budget = .error "#LIMIT!") ∧
  (∀ (fuel : Nat) (b : Phase2.Book) (seen : List (Nat × Nat))
      (si : Nat) (e : Phase2.Expr),
      (Phase2.evalExpr fuel b seen si e).run 0 = .error "#LIMIT!") ∧
  (tick.run 0 = .error "#LIMIT!")

/--PRIMARY SPEC
If calculation limits allow the initial check, trying to calculate a cell on a nonexistent
sheet or beyond a sheet’s last cell reports #REF! (invalid cell reference), before reading
that cell. -/
abbrev invalid_references : Prop :=
  (∀ (fuel budget si i : Nat) (b : Phase2.Book)
      (seen : List (Nat × Nat)) (h : b.size ≤ si),
      (Phase2.eval (fuel+1) b seen si i).run (budget+1) = .error "#REF!") ∧
  (∀ (fuel budget si i : Nat) (b : Phase2.Book)
      (seen : List (Nat × Nat)) (h : b[si]!.cells.size ≤ i),
      (Phase2.eval (fuel+1) b seen si i).run (budget+1) = .error "#REF!")

/--PRIMARY SPEC
If calculation limits allow the check, returning to an existing cell already being
calculated reports #CYCLE!: the calculation depends on itself, directly or through other
cells. -/
abbrev eval_cycle : Prop :=
  ∀ (fuel budget si i : Nat) (b : Phase2.Book)
    (seen : List (Nat × Nat)) (hs : si < b.size) (hi : i < b[si]!.cells.size)
    (h : (si,i) ∈ seen),
    (Phase2.eval (fuel+1) b seen si i).run (budget+1) = .error "#CYCLE!"

/--PRIMARY SPEC
Dividing by zero reports #DIV/0! when both sides have successfully calculated as numbers.
MOD and QUOTIENT also report #DIV/0! for a zero second number, as does raising zero to a
negative power, such as 0^-1. #DIV/0! means division by zero. -/
abbrev division_zero_errors : Prop :=
  (∀ (fuel n k l : Nat) (b : Phase2.Book)
      (seen : List (Nat × Nat)) (si : Nat) (a c : Phase2.Expr) (x : Rat)
      (ha : (Phase2.evalExpr fuel b seen si a).run n = .ok (.number x,k))
      (hc : (Phase2.evalExpr fuel b seen si c).run k = .ok (.number 0,l)),
      (Phase2.evalExpr (fuel+1) b seen si (.bin "/" a c)).run (n+1) = .error "#DIV/0!") ∧
  (∀ (x : Rat),
      MathFunctions.apply "MOD" [x,0] = .error "#DIV/0!") ∧
  (∀ (x : Rat),
      MathFunctions.apply "QUOTIENT" [x,0] = .error "#DIV/0!") ∧
  (∀ (y : Rat) (h : y < 0),
      MathFunctions.power 0 y = .error "#DIV/0!")

/--PRIMARY SPEC
ABS requires one number and MOD requires two. Supplying any other number of numeric inputs
reports #VALUE! (invalid input). -/
abbrev function_input_counts : Prop :=
  (∀ (xs : List Rat) (h : xs.length ≠ 1),
      MathFunctions.apply "ABS" xs = .error "#VALUE!") ∧
  (∀ (xs : List Rat) (h : xs.length ≠ 2),
      MathFunctions.apply "MOD" xs = .error "#VALUE!")

/--PRIMARY SPEC
ROUND reports #NUM! (invalid number) if its rounding-position setting is outside -100 to
100 after dropping any fractional part. For example, 100.9 is treated as 100. -/
abbrev round_digit_limit : Prop :=
  ∀ (x digits : Rat) (h : (MathFunctions.truncQ digits).natAbs > 100),
    MathFunctions.apply "ROUND" [x,digits] = .error "#NUM!"

/--PRIMARY SPEC
FACT, which multiplies the whole numbers from 1 up to a chosen number, reports #NUM!
(invalid number) for an input below 0 or above 170. -/
abbrev factorial_domain : Prop :=
  ∀ (x : Rat) (h : x < 0 ∨ 170 < x),
    MathFunctions.apply "FACT" [x] = .error "#NUM!"

/--PRIMARY SPEC
LOG asks what power of one number produces another. It reports #NUM! (invalid number) if
either number is zero or negative, or if the number being raised to a power is 1. -/
abbrev logarithm_domain : Prop :=
  ∀ (x base : Rat) (h : x ≤ 0 ∨ base ≤ 0 ∨ base = 1),
    MathFunctions.apply "LOG" [x,base] = .error "#NUM!"

/--PRIMARY SPEC
VAR.S, which measures how spread out a sample’s numbers are, reports #DIV/0! if given
fewer than two numbers. -/
abbrev sample_variance_too_small : Prop :=
  ∀ (xs : List Rat) (h : xs.length ≤ 1),
    MathFunctions.apply "VAR.S" xs = .error "#DIV/0!"

end LeanCalcSpec
