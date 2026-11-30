import CODE.LeanCalc

/-!
# Supporting specifications: Stability

These are internal proof interfaces, not additional user-facing promises.
Users can read SPECS_FOR_HUMANS without reading this file.
The corresponding proof bodies and private tactic lemmas remain in PROOF.
-/

set_option linter.unusedVariables false
namespace LeanCalcSpec

-- Budget-step identity used in compositional evaluator proofs.
/--SECONDARY SPEC
A tick with a positive work budget succeeds and subtracts exactly one. -/
abbrev tick_succ : Prop :=
  ∀ (budget : Nat),
    tick.run (budget+1) = .ok ((), budget)

end LeanCalcSpec
