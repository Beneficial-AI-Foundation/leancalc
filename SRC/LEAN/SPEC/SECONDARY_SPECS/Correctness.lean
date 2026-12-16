import CODE.LeanCalc

/-!
# Supporting specifications: Correctness

These are internal proof interfaces, not additional user-facing promises.
Users can read SPECS_FOR_HUMANS without reading this file.
The corresponding proof bodies and private tactic lemmas remain in PROOF.
-/

set_option linter.unusedVariables false
namespace LeanCalcSpec

-- Base case used to prove correctness of arbitrary exact expressions.
/--SECONDARY SPEC
A numeric literal evaluates to its exact rational value and uses one unit of work. -/
abbrev eval_number : Prop :=
  ∀ (fuel budget : Nat) (b : Phase2.Book) (seen : List (Nat × Nat))
    (si : Nat) (q : Rat),
    (Phase2.evalExpr (fuel+1) b seen si (.num q)).run (budget+1) =
      .ok (.number q, budget)

-- Connects the implementation helper to library laws used for nonnegativity and sign invariance.
/--SECONDARY SPEC
The ABS helper agrees with the rational library's mathematical absolute value. -/
abbrev abs_matches_rational_abs : Prop :=
  ∀ (q : Rat),
    MathFunctions.absQ q = q.abs

end LeanCalcSpec
