import CODE.FileFormats

/-!
# 2. Input/output: checked native-file round trips

Accepted native .lcalc bytes preserve the captured persisted fields and active tab. Serialization can fail safely. Disk durability, external edits, UI state, XLSX, Numbers and lossy exports are outside these contracts.

Each named Prop below is a specification; its matching theorem lives in PROOF.
-/

-- Named premises make contracts readable even when their proof terms are unused.
set_option linter.unusedVariables false
namespace LeanCalcSpec

/-- Every byte sequence accepted by the native serializer decodes to exactly the original captured persisted fields and active tab. -/
abbrev native_accepted_roundtrip : Prop :=
  ∀ (book : Phase2.Book) (active : Nat) (bytes : ByteArray)
    (h : NativePersistence.encodeChecked book active = .ok bytes),
    ∃ restored tab, NativePersistence.decodeBytes bytes = .ok (restored,tab) ∧
      NativePersistence.capture restored tab = NativePersistence.capture book active

/-- The public native read function recovers those same persisted fields from every accepted serialization. -/
abbrev native_public_read_roundtrip : Prop :=
  ∀ (book : Phase2.Book) (active : Nat) (bytes : ByteArray)
    (path : String) (ext : FileFormats.extension path = "lcalc")
    (accepted : NativePersistence.encodeChecked book active = .ok bytes),
    ∃ restored tab, FileFormats.read path bytes = pure ({book:=restored,active:=tab} : FileFormats.Opened) ∧
      NativePersistence.capture restored tab = NativePersistence.capture book active

/-- If the bytes read back equal the accepted bytes written, decoding recovers the original persisted fields; the filesystem equality is an explicit assumption. -/
abbrev native_reload_identical_bytes : Prop :=
  ∀ (book : Phase2.Book) (active : Nat)
    (written readBack : ByteArray)
    (saved : NativePersistence.encodeChecked book active = .ok written)
    (disk : readBack = written),
    ∃ restored tab, NativePersistence.decodeBytes readBack = .ok (restored,tab) ∧
      NativePersistence.capture restored tab = NativePersistence.capture book active

/-- The actual native byte producer routes through the serializer that checks for information loss. -/
abbrev native_bytes_use_checked_serializer : Prop :=
  ∀ (m : Phase2.Model) (delimiter : Char) (created : Bool)
    (path : String) (ext : FileFormats.extension path = "lcalc"),
    FileFormats.bytes m path delimiter created =
      IO.ofExcept (NativePersistence.encodeChecked m.book m.active)

/-- If decoding the proposed native output fails, the serializer rejects it with the decoder's message. -/
abbrev native_rejects_decode_failure : Prop :=
  ∀ (book : Phase2.Book) (active : Nat) (message : String)
    (h : NativePersistence.decodeBytes (Phase2.encodeBook book active).toUTF8 = .error message),
    NativePersistence.encodeChecked book active = .error ("Native save verification failed: "++message)

/-- If decoding changes any captured persisted field or active tab, the native serializer rejects the output. -/
abbrev native_rejects_information_loss : Prop :=
  ∀ (book restored : Phase2.Book) (active tab : Nat)
    (h : NativePersistence.decodeBytes (Phase2.encodeBook book active).toUTF8 = .ok (restored,tab))
    (different : NativePersistence.capture restored tab ≠ NativePersistence.capture book active),
    NativePersistence.encodeChecked book active =
      .error "Native save verification failed: the encoded workbook would lose information."

/-- Encoding any Lean string as UTF-8 and decoding it recovers exactly that string, including Unicode. -/
abbrev native_utf8_roundtrip : Prop :=
  ∀ (text : String),
    String.fromUTF8? text.toUTF8 = some text

/-- The native decoder rejects invalid UTF-8 bytes with an explicit error. -/
abbrev native_invalid_utf8_rejected : Prop :=
  ∀ (bytes : ByteArray) (h : ¬ bytes.IsValidUTF8),
    NativePersistence.decodeBytes bytes = .error "Native file must be UTF-8."

end LeanCalcSpec
