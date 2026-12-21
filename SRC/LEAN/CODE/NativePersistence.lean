import CODE.Phase2

/- A checked native serialization boundary. Equality compares the persisted
   data, not the internal balancing shape of a sparse tree or session history. -/
namespace NativePersistence
open Lean Phase2

deriving instance DecidableEq for CellStyle
deriving instance DecidableEq for ColumnStyle
deriving instance DecidableEq for SheetObject

structure StoredSheet where
  name : String
  date1904 : Bool
  size : Nat
  entries : List (Nat × String)
  styles : Array CellStyle
  columns : Array ColumnStyle
  objects : Array SheetObject
  deriving DecidableEq

structure StoredWorkbook where
  sheets : Array StoredSheet
  active : Nat
  deriving DecidableEq

def capture (book : Book) (active : Nat) : StoredWorkbook :=
  {sheets:=book.map (fun s => {name:=s.name,date1904:=s.date1904,size:=s.cells.size,entries:=s.cells.entries.toList,styles:=s.styles,columns:=s.columns,objects:=s.objects}),active:=active}

def decodeBytes (bytes : ByteArray) : Except String (Book × Nat) :=
  match String.fromUTF8? bytes with
  | none => .error "Native file must be UTF-8."
  | some text => decodeBook text

-- Workbook Save/Save As use this function. No bytes are offered to the writer
-- unless the actual decoder recovers every persisted field exactly.
def encodeChecked (book : Book) (active : Nat) : Except String ByteArray :=
  let bytes := (encodeBook book active).toUTF8
  match decodeBytes bytes with
  | .error message => .error ("Native save verification failed: "++message)
  | .ok (restored,tab) =>
    if capture restored tab = capture book active then .ok bytes
    else .error "Native save verification failed: the encoded workbook would lose information."

end NativePersistence
