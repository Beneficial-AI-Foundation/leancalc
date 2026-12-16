import CODE.LeanCalc

/-!
# Supporting specifications: Privacy

These are internal proof interfaces, not additional user-facing promises.
Users can read SPECS_FOR_HUMANS without reading this file.
The corresponding proof bodies and private tactic lemmas remain in PROOF.
-/

set_option linter.unusedVariables false
namespace LeanCalcSpec

-- Successful-reader identity used to connect accepted serialized bytes to the public read path.
/--SECONDARY SPEC
Given already supplied valid native bytes, the read adapter only returns the decoded workbook; this does not describe the earlier operating-system file read. -/
abbrev native_read_success_is_pure : Prop :=
  ∀ (path : String) (bytes : ByteArray) (book : Phase2.Book) (active : Nat)
    (ext : FileFormats.extension path = "lcalc")
    (decoded : NativePersistence.decodeBytes bytes = .ok (book,active)),
    FileFormats.read path bytes = pure ({book:=book,active:=active} : FileFormats.Opened)

end LeanCalcSpec
