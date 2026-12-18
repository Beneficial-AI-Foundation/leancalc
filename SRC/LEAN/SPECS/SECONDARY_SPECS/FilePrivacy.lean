import SPECS.SPECS_FOR_HUMANS.«Privacy & Security».SavingFiles

/-!
# Supporting specifications: FilePrivacy

These are internal proof interfaces, not additional user-facing promises.
Users can read SPECS_FOR_HUMANS without reading this file.
The corresponding proof bodies and private tactic lemmas remain in PROOFS.
-/

set_option linter.unusedVariables false
namespace LeanCalcSpec

-- Connects the save continuation to the real handler, supporting interpretation of cancelled-save and conflict guarantees.
/--SECONDARY SPEC
Save commits the editor, chooses the existing or requested path according to writability and Save As, then delegates to saveToPath.
-/
def save_file_decomposition : Prop :=
  ∀ (saveAs : Bool),
    saveFile saveAs = (do
  commit
  let old ← filePath.get
  let path ← if saveAs || old == "" || !FileFormats.writable old then chooseSavePath old else pure old
  saveToPath old path)

-- Connects the post-prompt model to the real handler, supporting interpretation of the cancellation guarantees.
/--SECONDARY SPEC
The real unsaved-changes handler commits, checks for changes, asks the user when needed, and uses the specified post-prompt decision.
-/
def discard_prompt_decomposition : Prop :=
  mayDiscard = (do
    commit
    if (← model.get).book == (← saved.get) then return true
    let answer ← tk #["tk_messageBox","-type","yesnocancel","-icon","question","-message","Save changes to this workbook?"]
    discardDecision answer)

end LeanCalcSpec
