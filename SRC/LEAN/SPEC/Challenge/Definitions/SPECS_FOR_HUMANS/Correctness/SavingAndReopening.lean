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
When LeanCalc's .lcalc save check accepts a workbook's file data, reading that data back
unchanged gives exactly the same sheet names and sizes, cell contents, cell and column
formatting, inserted objects and active sheet. The proof covers the file data that
LeanCalc's save check accepts and the file reader that Open uses, not the Save and Open
commands as a whole. The Undo history, screen settings, disk failures and changes made to
the file by other programs are outside this promise.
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
LeanCalc's save check for .lcalc files refuses file data that would not read back the same
as your workbook. If the data cannot be read back, the check fails and gives the reason.
If a sheet name or size, a cell's contents, cell or column formatting, an inserted object
or the active sheet would come back different, the check fails with a message that
information would be lost.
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
Text in any language converts to UTF-8, the standard character encoding that .lcalc files
use, and back again without any change. LeanCalc's .lcalc reader rejects a file that is
not valid UTF-8 with an error instead of reading it.
-/
def native_text_preservation : Prop :=
  (∀ (text : String),
      String.fromUTF8? text.toUTF8 = some text) ∧
  (∀ (bytes : ByteArray) (h : ¬ bytes.IsValidUTF8),
      NativePersistence.decodeBytes bytes = .error "Native file must be UTF-8.")

end LeanCalcSpec
