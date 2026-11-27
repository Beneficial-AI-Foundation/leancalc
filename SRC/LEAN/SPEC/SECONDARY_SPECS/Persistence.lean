import CODE.LeanCalc

/-!
# Supporting specifications: Persistence

These are internal proof interfaces, not additional user-facing promises.
Users can read SPECS_FOR_HUMANS without reading this file.
The corresponding proof bodies and private tactic lemmas remain in PROOF.
-/

set_option linter.unusedVariables false
namespace LeanCalcSpec

-- Internal serializer lemma used to prove recovery through the public read path and unchanged disk bytes.
/--SECONDARY SPEC
Every byte sequence accepted by the native serializer decodes to exactly the original captured persisted fields and active tab. -/
abbrev native_accepted_roundtrip : Prop :=
  ∀ (book : Phase2.Book) (active : Nat) (bytes : ByteArray)
    (h : NativePersistence.encodeChecked book active = .ok bytes),
    ∃ restored tab, NativePersistence.decodeBytes bytes = .ok (restored,tab) ∧
      NativePersistence.capture restored tab = NativePersistence.capture book active

-- Routing identity used to prove that rejected native encoding cannot reach a write.
/--SECONDARY SPEC
The actual native byte producer routes through the serializer that checks for information loss. -/
abbrev native_bytes_use_checked_serializer : Prop :=
  ∀ (m : Phase2.Model) (delimiter : Char) (created : Bool)
    (path : String) (ext : FileFormats.extension path = "lcalc"),
    FileFormats.bytes m path delimiter created =
      IO.ofExcept (NativePersistence.encodeChecked m.book m.active)

end LeanCalcSpec
