import CODE.NativePersistence
import CODE.Presentation
import CODE.Engine
/-!
# Reading and writing spreadsheet files, as seen by the engine

LeanCalc's own `.lcalc` format and the text formats are decoded and encoded
here by ordinary calculation. Other programs' formats are handed to a
converter through the `decodeForeign` and `encodeForeign` effects.
-/
namespace FileFormats
open Lean Phase2 Engine
def extension (path : String) := ((path.toLower.splitOn ".").getLastD "")
def readable (path : String) := ["lcalc","csv","tsv","txt","ods","xlsx","numbers","xls"].contains (extension path)
def writable (path : String) := ["lcalc","csv","tsv","txt","ods","xlsx","numbers"].contains (extension path)
def textFormat (path : String) := ["csv","tsv","txt"].contains (extension path)
def fileTypes := "{{Spreadsheets} {.lcalc .xlsx .numbers .ods .csv .tsv .txt .xls}} {{All files} {*}}"
/-- The path the user meant when the Save window has added its default extension after
an extension the user typed: `W6.xlsx.lcalc` means `W6.xlsx`. Nothing changes when the
name was the one the window proposed, or when what precedes the added extension is not a
format LeanCalc can save. -/
def typedSavePath (chosen proposedName defaultExtension : String) : String :=
  let suffix := "." ++ defaultExtension
  let stem := (chosen.dropEnd suffix.length).toString
  if chosen.toLower.endsWith suffix.toLower && writable stem &&
      (System.FilePath.mk chosen).fileName != some proposedName then stem else chosen

def saveTypes := "{{Spreadsheets} {.lcalc .xlsx .numbers .ods .csv .tsv .txt}} {{All files} {*}}"

def cleanCSV (text : String) : String := if text.startsWith "\uFEFF" then text.drop 1 |>.toString else text

def delimiterScore (text : String) (d : Char) (strict : Bool := false) : Nat :=
  match parseDelimited text d 1000 strict with
  | .error _ => 0
  | .ok rows =>
    let rows := rows.filter (fun r => r.any (· != ""))
    let width := rows[0]?.map Array.size |>.getD 0
    if width <= 1 then 0 else
      (if rows.all (fun r => r.size == width) then 1000000 else 0) + rows.size*100 + min width 99

def csvInput (text : String) : String × Char :=
  let text := cleanCSV text
  if text.startsWith "sep=;\r\n" then (text.drop 7 |>.toString,';')
  else if text.startsWith "sep=,\r\n" then (text.drop 7 |>.toString,',')
  else if text.startsWith "sep=;\n" then (text.drop 6 |>.toString,';')
  else if text.startsWith "sep=,\n" then (text.drop 6 |>.toString,',')
  else
    -- Score with the strict rule first, so that a quotation mark inside a field cannot make
    -- the wrong delimiter read; the lenient rule decides only when neither reads strictly.
    let semi := delimiterScore text ';' true
    let comma := delimiterScore text ',' true
    if semi == 0 && comma == 0 then (text,if delimiterScore text ';' > delimiterScore text ',' then ';' else ',')
    else (text,if semi > comma then ';' else ',')

structure Opened where
  book : Book
  active : Nat := 0
  delimiter : Char := ','

/-- The workbook in a file's contents. -/
def read (path : String) (bytes : ByteArray) : Engine Opened := do
  if !readable path then fail "Unsupported spreadsheet filename extension."
  let ext := extension path
  if ext == "lcalc" then
    let (book,active) ← unwrap (NativePersistence.decodeBytes bytes)
    return {book,active}
  if textFormat path then
    let some text := String.fromUTF8? bytes | fail "Text spreadsheets must be UTF-8."
    let (text,delimiter) := if ext == "csv" then csvInput text else (cleanCSV text,'\t')
    let m : Model := {book:=singleBook (Sheet.blank 26000)}
    let m ← unwrap (importCSV m text delimiter)
    return {book:=m.book,delimiter}
  match ← ask (.decodeForeign ext bytes) with
  | .workbook book active => return {book,active}
  | .failed message => fail message
  | _ => fail "Unexpected answer from the file converter."

/-- Whether an existing file was written by LeanCalc. Only asked for formats
where another program could have written it. -/
def isOurs (path : String) : Engine Bool := do
  if !["xlsx","numbers"].contains (extension path) then return true
  match ← ask (.createdHere path) with
  | .text "1" => pure true
  | _ => pure false

def needsForeignWarning (path : String) (present ours : Bool) :=
  present && !ours && ["xlsx","numbers"].contains (extension path)

def lossy (m : Model) (path : String) : Bool :=
  if textFormat path then m.book.size > 1 ||
    m.book.any (fun s => !s.styles.isEmpty || !s.columns.isEmpty || !s.objects.isEmpty || s.cells.any (fun v => (trim v).startsWith "="))
  else (["xlsx","numbers"].contains (extension path) && m.book.any (fun s => !s.objects.isEmpty)) ||
    (extension path != "lcalc" && m.book.any (fun s => s.styles.any (·.textLayout != "clip")))

/-- The file contents for a workbook. -/
def bytes (m : Model) (path : String) (delimiter : Char) (created : Bool) : Engine ByteArray := do
  match extension path with
  | "lcalc" => unwrap (NativePersistence.encodeChecked m.book m.active)
  | "csv" => pure (exportCSV m delimiter (some (Incremental.forValues m.book))).toUTF8
  | "tsv" | "txt" => pure (exportCSV m '\t' (some (Incremental.forValues m.book))).toUTF8
  | "ods" | "xlsx" | "numbers" =>
    match ← ask (.encodeForeign (extension path) m.book m.active created) with
    | .bytes value => pure value
    | .failed message => fail message
    | _ => fail "Unexpected answer from the file converter."
  | _ => fail "Save as .lcalc, .xlsx, .numbers, .ods, .csv, .tsv or .txt. Legacy .xls is input only."

-- PDF contains the active sheet's displayed values and cell formatting.
def pdfDescription (m : Model) : Json := Id.run do
  let s := m.book[m.active]!
  let values := Incremental.forValues m.book
  let rect := Presentation.usedRect s.cells
  let mut rows := #[]
  for row in [:rect.bottom+1] do
    let mut cells := #[]
    for col in [:rect.right+1] do
      let i := row*26+col
      let style := Presentation.styleAt s i
      cells := cells.push (Json.mkObj [("text",toJson (Presentation.shown values m.active i)),
        ("style",toJson {style with fontFamily:=Presentation.fontName style.fontFamily})])
    rows := rows.push (toJson cells)
  return Json.mkObj [("title",toJson s.name),("rows",toJson rows),("columns",toJson s.columns)]

def pdf (m : Model) : Engine ByteArray := do
  match ← ask (.pdf (pdfDescription m).compress) with
  | .bytes value => pure value
  | .failed message => fail message
  | _ => fail "Unexpected answer from the PDF writer."
end FileFormats
