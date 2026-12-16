import CODE.LeanCalc

/-!
# Supporting specifications: Editing

These are internal proof interfaces, not additional user-facing promises.
Users can read SPECS_FOR_HUMANS without reading this file.
The corresponding proof bodies and private tactic lemmas remain in PROOF.
-/

set_option linter.unusedVariables false
namespace LeanCalcSpec

-- Size identity used to prove bounded and reversed extraction.
/--SECONDARY SPEC
Extraction reports exactly the requested interval length after clipping its upper endpoint to the sheet size. -/
abbrev extract_size : Prop :=
  ∀ (s : Sheet) (first last : Nat),
    (s.extract first last).size = min last s.size - first

end LeanCalcSpec
