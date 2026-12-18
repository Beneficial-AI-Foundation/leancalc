import CODE.FileFormats

/-!
# Input/output: checked native-file round trips

Accepted native .lcalc bytes preserve the captured persisted fields and active tab. Serialization can fail safely. Disk durability, external edits, UI state, XLSX, Numbers and lossy exports are outside these contracts.

These are user-facing promises, subject to the premises in each statement.
Their proofs live in PROOFS; supporting specs are kept in SECONDARY_SPECS.
-/

-- Named premises make contracts readable even when their proof terms are unused.
set_option linter.unusedVariables false
namespace LeanCalcSpec

/--PRIMARY SPEC
A .lcalc file is only accepted for saving after LeanCalc has checked it. If such a file is
later opened unchanged, you get back exactly the same sheet names and sizes, cell
contents, cell and column formatting, inserted objects and active sheet. Disk failures,
changes made to the file by other programs, the Undo history and screen settings are
outside this promise.
-/
def saved_lcalc_reopens_identically : Prop :=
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
stored cell content, cell or column formatting, inserted object, or the active sheet.
-/
def lossy_lcalc_save_is_refused : Prop :=
  (∀ (book restored : Phase2.Book) (active tab : Nat)
      (h : NativePersistence.decodeBytes (Phase2.encodeBook book active).toUTF8 = .ok (restored,tab))
      (different : NativePersistence.capture restored tab ≠ NativePersistence.capture book active),
      NativePersistence.encodeChecked book active =
        .error "Native save verification failed: the encoded workbook would lose information.") ∧
  (∀ (book : Phase2.Book) (active : Nat) (message : String)
      (h : NativePersistence.decodeBytes (Phase2.encodeBook book active).toUTF8 = .error message),
      NativePersistence.encodeChecked book active = .error ("Native save verification failed: "++message))

/--PRIMARY SPEC
Text stored in the standard UTF-8 form (a common way of storing characters from any
language) reads back exactly as it was. A .lcalc file that is not valid UTF-8 is rejected
with an error rather than opened.
-/
def native_text_preservation : Prop :=
  (∀ (text : String),
      String.fromUTF8? text.toUTF8 = some text) ∧
  (∀ (bytes : ByteArray) (h : ¬ bytes.IsValidUTF8),
      NativePersistence.decodeBytes bytes = .error "Native file must be UTF-8.")

end LeanCalcSpec
