import CODE.FileFormats

/-!
# Input/output: checked native-file round trips

Accepted native .lcalc bytes preserve the captured persisted fields and active tab. Serialization can fail safely. Disk durability, external edits, UI state, XLSX, Numbers and lossy exports are outside these contracts.

These are user-facing promises, subject to the premises in each statement.
Their proofs live in PROOF; supporting specs are kept in SECONDARY_SPECS.
-/

-- Named premises make contracts readable even when their proof terms are unused.
set_option linter.unusedVariables false
namespace LeanCalcSpec

/--PRIMARY SPEC
If .lcalc data passes the save checks and is later read back unchanged, interpreting that
data restores the sheet names and sizes, stored cell contents, cell and column formatting,
inserted objects and active sheet exactly. The app’s .lcalc reader also restores these
items from the accepted data. Disk reliability, file location, Undo history and other
screen settings are outside this promise. -/
abbrev native_file_roundtrip : Prop :=
  (∀ (book : Phase2.Book) (active : Nat)
      (written readBack : ByteArray)
      (saved : NativePersistence.encodeChecked book active = .ok written)
      (disk : readBack = written),
      ∃ restored tab, NativePersistence.decodeBytes readBack = .ok (restored,tab) ∧
        NativePersistence.capture restored tab = NativePersistence.capture book active) ∧
  (∀ (book : Phase2.Book) (active : Nat) (bytes : ByteArray)
      (path : String) (ext : FileFormats.extension path = "lcalc")
      (accepted : NativePersistence.encodeChecked book active = .ok bytes),
      ∃ restored tab, FileFormats.read path bytes = pure ({book:=restored,active:=tab} : FileFormats.Opened) ∧
        NativePersistence.capture restored tab = NativePersistence.capture book active)

/--PRIMARY SPEC
The .lcalc save check reads the proposed file data back before accepting it. It rejects
data that cannot be read, reporting the reason, or that changes any sheet name or size,
stored cell content, cell or column formatting, inserted object, or the active sheet. -/
abbrev native_save_verification : Prop :=
  (∀ (book restored : Phase2.Book) (active tab : Nat)
      (h : NativePersistence.decodeBytes (Phase2.encodeBook book active).toUTF8 = .ok (restored,tab))
      (different : NativePersistence.capture restored tab ≠ NativePersistence.capture book active),
      NativePersistence.encodeChecked book active =
        .error "Native save verification failed: the encoded workbook would lose information.") ∧
  (∀ (book : Phase2.Book) (active : Nat) (message : String)
      (h : NativePersistence.decodeBytes (Phase2.encodeBook book active).toUTF8 = .error message),
      NativePersistence.encodeChecked book active = .error ("Native save verification failed: "++message))

/--PRIMARY SPEC
Converting text to UTF-8 (a standard way of storing text characters as numbers) and back
preserves it exactly, including characters from different languages. The .lcalc reader
reports an error if supplied data does not follow UTF-8’s rules. -/
abbrev native_text_preservation : Prop :=
  (∀ (text : String),
      String.fromUTF8? text.toUTF8 = some text) ∧
  (∀ (bytes : ByteArray) (h : ¬ bytes.IsValidUTF8),
      NativePersistence.decodeBytes bytes = .error "Native file must be UTF-8.")

end LeanCalcSpec
